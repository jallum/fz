use super::*;

/// One requested product and the exact position at which its producer yielded.
pub(super) struct Traversal {
    pub scope: ProductScope,
    pub key: ProductKey,
    stack: Vec<ProductWaitFrame>,
    current: Option<SelectedProduct>,
    last_wait: Option<Rc<ProductWaitBatch>>,
    facts_left: usize,
    pub jobs_on_fact: u64,
    pub work: ProductValidation,
}

impl Traversal {
    pub fn new(scope: ProductScope, key: ProductKey) -> Self {
        Self {
            scope,
            current: Some(SelectedProduct::Owned(key.clone())),
            key,
            stack: Vec::new(),
            last_wait: None,
            facts_left: 0,
            jobs_on_fact: 0,
            work: ProductValidation::default(),
        }
    }

    pub fn address(&self) -> ProductAddress {
        ProductAddress::in_session(self.scope, self.key.clone())
    }

    pub fn demand<T: crate::telemetry::Telemetry>(&self, world: &mut World, driver: &mut ProductDriver<'_, T>) -> u64 {
        let pokes = self.waiting_on().map_or(0, |fact| {
            world.demand_fact_producer(fact.fact(), WorkStartReason::BlockedWaiterExpansion)
        });
        driver.session_mut().record_producer_pokes(pokes);
        pokes
    }

    pub fn count_job(&mut self, budget: u64) -> Option<&FactUse<FactKey>> {
        self.jobs_on_fact += 1;
        if self.jobs_on_fact > budget {
            self.waiting_on()
        } else {
            None
        }
    }

    pub fn selected(&self) -> &ProductKey {
        self.current.as_ref().expect("ready product").key()
    }

    pub fn resumed_intermediate_owner(&self) -> Option<&ProductKey> {
        let Some(SelectedProduct::Owner(batch)) = &self.current else {
            return None;
        };
        (batch.owner != self.key).then_some(&batch.owner)
    }

    pub fn external(&self) -> Option<&ProductKey> {
        let selected = self.current.as_ref()?.key();
        matches!(self.scope,ProductScope::Root(_) if selected.is_program_scoped()).then_some(selected)
    }

    pub fn ready<T: crate::telemetry::Telemetry>(
        &self,
        world: &World,
        tel: &T,
        sessions: &mut ProductSessions,
    ) -> bool {
        if sessions.traversal_invalidated(self.scope, tel, world.types()) {
            return true;
        }
        if let Some(fact) = self.waiting_on() {
            return product_fact_wait_is_satisfied(world, fact);
        }
        self.external().is_some_and(|key| {
            sessions
                .product(&ProductAddress::in_session(ProductScope::Program, key.clone()))
                .is_some()
        })
    }

    pub fn last_wait(&self) -> Option<(&ProductKey, &[PullWait])> {
        self.last_wait
            .as_ref()
            .map(|batch| (&batch.owner, batch.waits.as_slice()))
    }

    pub fn waiting_on(&self) -> Option<&FactUse<FactKey>> {
        let index = self.facts_left.checked_sub(1)?;
        let PullWait::Fact(fact) = &self.stack.last()?.batch.waits[index] else {
            unreachable!("fact prefix")
        };
        Some(fact)
    }

    pub fn fact_questions(&self) -> impl Iterator<Item = &FactUse<FactKey>> {
        self.stack
            .last()
            .into_iter()
            .flat_map(|f| f.batch.waits.iter())
            .filter_map(|wait| match wait {
                PullWait::Fact(usage) => Some(usage),
                PullWait::Product(_) => None,
            })
    }

    pub fn settled_questions(&self) -> impl Iterator<Item = &FactKey> {
        self.fact_questions()
            .filter(|usage| usage.readiness() == FactReadiness::Settled)
            .map(FactUse::fact)
    }

    pub fn reconcile<T: crate::telemetry::Telemetry>(
        &mut self,
        driver: &mut ProductDriver<'_, T>,
        world: &World,
    ) -> bool {
        if let Some(owner) = reconcile_wait_frames(
            &mut self.stack,
            driver,
            world.types(),
            self.current.as_ref().map(SelectedProduct::key),
            &mut self.work,
        ) {
            self.current = Some(owner);
            self.facts_left = 0;
            self.jobs_on_fact = 0;
            return true;
        }
        false
    }

    pub fn prepare<T: crate::telemetry::Telemetry>(&mut self, driver: &mut ProductDriver<'_, T>, world: &World) {
        self.reconcile(driver, world);
        while self
            .waiting_on()
            .is_some_and(|fact| product_fact_wait_is_satisfied(world, fact))
        {
            self.facts_left -= 1;
            self.jobs_on_fact = 0;
        }
        if self.facts_left == 0 && self.current.is_none() {
            self.current = next_waiting_product(&mut self.stack, driver, world.types(), &mut self.work);
        }
    }

    pub fn produced<T: crate::telemetry::Telemetry>(&mut self, driver: &mut ProductDriver<'_, T>, world: &World) {
        release_selected(
            &self.stack,
            driver,
            self.current.as_ref().unwrap().key(),
            &mut self.work,
        );
        self.current = Some(
            next_waiting_product(&mut self.stack, driver, world.types(), &mut self.work)
                .unwrap_or_else(|| SelectedProduct::Owned(self.key.clone())),
        );
    }

    pub fn wait<T: crate::telemetry::Telemetry>(
        &mut self,
        driver: &mut ProductDriver<'_, T>,
        world: &World,
        mut waits: Vec<PullWait>,
    ) {
        sort_product_waits(world.types(), &mut waits);
        waits.dedup();
        let fact_count = waits
            .iter()
            .take_while(|wait| matches!(wait, PullWait::Fact(_)))
            .count();
        let owner = self.current.as_ref().unwrap().key();
        let request = if self.scope == ProductScope::Program {
            None
        } else {
            driver.register_wait_frame(owner, self.stack.len())
        };
        if let Some(request) = request {
            for wait in &waits[fact_count..] {
                let PullWait::Product(product) = wait else {
                    unreachable!("product suffix")
                };
                driver.admit_wait_frame_product(owner, request, product);
            }
            driver.collect_wait_frame_work(owner, &mut self.work);
        }
        self.last_wait = None;
        let frame = ProductWaitFrame::take_selection(&mut self.current, request, waits, fact_count);
        self.last_wait = Some(Rc::clone(&frame.batch));
        self.stack.push(frame);
        self.facts_left = fact_count;
        self.jobs_on_fact = 0;
    }

    pub fn finish<T: crate::telemetry::Telemetry>(
        &mut self,
        driver: &mut ProductDriver<'_, T>,
        world: &World,
        tel: &T,
    ) {
        let _ = driver.reconcile_wait_frames(world.types());
        discard_wait_frames(
            &mut self.stack,
            driver,
            0,
            self.current.as_ref().map(SelectedProduct::key),
            &mut self.work,
        );
        driver.finish_wait_frames();
        self.work.report(tel, &self.key);
    }
}
