//! The equations fixture 01968 hands to `minimise`, as hand-built descriptors: 1,145 distinct
//! emptiness and containment questions, which cost 7,993,842 asked when no answer is kept,
//! 28,339 when an answer that used no outside assumption is kept for the rest of the root question,
//! and fewer still when an answer about the settle's own nodes is kept until the settle ends.
use super::*;
use crate::kernel::bits::BasicBits;
use crate::kernel::cell::ConsSig;
use crate::kernel::conj::Conj;
use crate::kernel::descr::Descr;
use crate::kernel::sigs::ListSig;

fn u(t: &mut Types, parts: &[Ty]) -> Ty {
    let mut acc = t.none();
    for p in parts {
        acc = t.union(acc, *p);
    }
    acc
}

struct System {
    nodes: Vec<Descr>,
    #[allow(dead_code)]
    roots: Vec<usize>,
}

fn system() -> (Types, System) {
    let mut types = Types::new();
    let t = &mut types;
    t.interner.recursion.active = true;
    let p2 = t.empty_list();
    let v3 = u(t, &[p2]);
    let p10 = t.str_t();
    let v11 = u(t, &[p10]);
    let c44 = t.recursive(1, |t, me| {
        let k38 = me[0];
        let k39 = v3;
        let p40 = t.int();
        let p41 = t.str_t();
        let p42 = t.empty_list();
        let p43 = t.intern(Descr::non_empty_list_of(k38, k39));
        vec![u(t, &[p40, p41, p42, p43])]
    });
    let c55 = t.recursive(2, |t, me| {
        let k25 = me[0];
        let k26 = v3;
        let k27 = me[1];
        let k28 = v11;
        let p29 = t.int();
        let p30 = t.empty_list();
        let p31 = t.intern(Descr::non_empty_list_of(k25, k26));
        let p32 = t.empty_list();
        let p33 = t.intern(Descr::non_empty_list_of(k27, k28));
        let k34 = me[0];
        let k35 = v3;
        let k36 = me[1];
        let k37 = v11;
        let k45 = c44[0];
        let k46 = v3;
        let p47 = t.int();
        let p48 = t.str_t();
        let p49 = t.empty_list();
        let p50 = t.intern(Descr::non_empty_list_of(k34, k35));
        let p51 = t.empty_list();
        let p52 = t.intern(Descr::non_empty_list_of(k36, k37));
        let p53 = t.empty_list();
        let p54 = t.intern(Descr::non_empty_list_of(k45, k46));
        vec![
            u(t, &[p29, p30, p31, p32, p33]),
            u(t, &[p47, p48, p49, p50, p51, p52, p53, p54]),
        ]
    });
    let c94 = t.recursive(2, |t, me| {
        let k72 = me[0];
        let k73 = v11;
        let k74 = me[1];
        let k75 = v3;
        let k76 = c44[0];
        let k77 = v3;
        let p78 = t.str_t();
        let p79 = t.empty_list();
        let p80 = t.intern(Descr::non_empty_list_of(k72, k73));
        let p81 = t.empty_list();
        let p82 = t.intern(Descr::non_empty_list_of(k74, k75));
        let p83 = t.empty_list();
        let p84 = t.intern(Descr::non_empty_list_of(k76, k77));
        let k85 = me[0];
        let k86 = v11;
        let k87 = me[1];
        let k88 = v3;
        let p89 = t.int();
        let p90 = t.empty_list();
        let p91 = t.intern(Descr::non_empty_list_of(k85, k86));
        let p92 = t.empty_list();
        let p93 = t.intern(Descr::non_empty_list_of(k87, k88));
        vec![
            u(t, &[p78, p79, p80, p81, p82, p83, p84]),
            u(t, &[p89, p90, p91, p92, p93]),
        ]
    });
    let c102 = t.recursive(1, |t, me| {
        let k70 = me[0];
        let k71 = v3;
        let k95 = c94[0];
        let k96 = v11;
        let p97 = t.int();
        let p98 = t.empty_list();
        let p99 = t.intern(Descr::non_empty_list_of(k70, k71));
        let p100 = t.empty_list();
        let p101 = t.intern(Descr::non_empty_list_of(k95, k96));
        vec![u(t, &[p97, p98, p99, p100, p101])]
    });
    let c124 = t.recursive(2, |t, me| {
        let k105 = me[0];
        let k106 = v11;
        let k107 = me[1];
        let k108 = v3;
        let p109 = t.str_t();
        let p110 = t.empty_list();
        let p111 = t.intern(Descr::non_empty_list_of(k105, k106));
        let p112 = t.empty_list();
        let p113 = t.intern(Descr::non_empty_list_of(k107, k108));
        let k114 = me[0];
        let k115 = v11;
        let k116 = me[1];
        let k117 = v3;
        let p118 = t.int();
        let p119 = t.str_t();
        let p120 = t.empty_list();
        let p121 = t.intern(Descr::non_empty_list_of(k114, k115));
        let p122 = t.empty_list();
        let p123 = t.intern(Descr::non_empty_list_of(k116, k117));
        vec![
            u(t, &[p109, p110, p111, p112, p113]),
            u(t, &[p118, p119, p120, p121, p122, p123]),
        ]
    });
    let c133 = t.recursive(1, |t, me| {
        let k68 = me[0];
        let k69 = v3;
        let k103 = c102[0];
        let k104 = v3;
        let k125 = c124[0];
        let k126 = v11;
        let p127 = t.empty_list();
        let p128 = t.intern(Descr::non_empty_list_of(k68, k69));
        let p129 = t.empty_list();
        let p130 = t.intern(Descr::non_empty_list_of(k103, k104));
        let p131 = t.empty_list();
        let p132 = t.intern(Descr::non_empty_list_of(k125, k126));
        vec![u(t, &[p127, p128, p129, p130, p131, p132])]
    });
    let c178 = t.recursive(1, |t, me| {
        let k168 = me[0];
        let k169 = v3;
        let k170 = me[0];
        let k171 = v11;
        let p172 = t.int();
        let p173 = t.str_t();
        let p174 = t.empty_list();
        let p175 = t.intern(Descr::non_empty_list_of(k168, k169));
        let p176 = t.empty_list();
        let p177 = t.intern(Descr::non_empty_list_of(k170, k171));
        vec![u(t, &[p172, p173, p174, p175, p176, p177])]
    });
    let k277 = c178[0];
    let k278 = v11;
    let k279 = c55[0];
    let k280 = v3;
    let p281 = t.empty_list();
    let p282 = t.intern(Descr::non_empty_list_of(k277, k278));
    let p283 = t.empty_list();
    let p284 = t.intern(Descr::non_empty_list_of(k279, k280));
    let v285 = u(t, &[p281, p282, p283, p284]);
    let k288 = c133[0];
    let k289 = v3;
    let k290 = c124[0];
    let k291 = v11;
    let k292 = c55[0];
    let k293 = v3;
    let p294 = t.intern(Descr::non_empty_list_of(k288, k289));
    let p295 = t.intern(Descr::non_empty_list_of(k290, k291));
    let p296 = t.intern(Descr::non_empty_list_of(k292, k293));
    let v297 = u(t, &[p294, p295, p296]);
    let k1 = Ty(NODE_BASE + 1);
    let k4 = v3;
    let k5 = Ty(NODE_BASE + 4);
    let k6 = v3;
    let k7 = Ty(NODE_BASE + 8);
    let k8 = v3;
    let k9 = Ty(NODE_BASE + 13);
    let k12 = v11;
    let k13 = Ty(NODE_BASE + 2);
    let k14 = v11;
    let k15 = Ty(NODE_BASE + 3);
    let k16 = v3;
    let k17 = Ty(NODE_BASE + 16);
    let k18 = v3;
    let k19 = Ty(NODE_BASE + 16);
    let k20 = v11;
    let k21 = Ty(NODE_BASE + 3);
    let k22 = v3;
    let k23 = Ty(NODE_BASE + 17);
    let k24 = v11;
    let k56 = c55[0];
    let k57 = v3;
    let k58 = Ty(NODE_BASE + 5);
    let k59 = v3;
    let k60 = Ty(NODE_BASE + 6);
    let k61 = v11;
    let k62 = Ty(NODE_BASE + 7);
    let k63 = v3;
    let k64 = Ty(NODE_BASE + 5);
    let k65 = v3;
    let k66 = Ty(NODE_BASE + 18);
    let k67 = v11;
    let k134 = c133[0];
    let k135 = v3;
    let k136 = c102[0];
    let k137 = v3;
    let k138 = Ty(NODE_BASE + 19);
    let k139 = v11;
    let k140 = Ty(NODE_BASE + 20);
    let k141 = v3;
    let k142 = Ty(NODE_BASE + 7);
    let k143 = v3;
    let k144 = Ty(NODE_BASE + 21);
    let k145 = v11;
    let k146 = c55[0];
    let k147 = v3;
    let k148 = Ty(NODE_BASE + 9);
    let k149 = v3;
    let k150 = Ty(NODE_BASE + 10);
    let k151 = v3;
    let k152 = Ty(NODE_BASE + 11);
    let k153 = v3;
    let k154 = Ty(NODE_BASE + 12);
    let k155 = v11;
    let k156 = Ty(NODE_BASE + 9);
    let k157 = v3;
    let k158 = Ty(NODE_BASE + 22);
    let k159 = v11;
    let k160 = c55[0];
    let k161 = v3;
    let k162 = Ty(NODE_BASE + 10);
    let k163 = v3;
    let k164 = Ty(NODE_BASE + 23);
    let k165 = v11;
    let k166 = c133[0];
    let k167 = v3;
    let k179 = c178[0];
    let k180 = v11;
    let k181 = c55[0];
    let k182 = v3;
    let k183 = Ty(NODE_BASE + 11);
    let k184 = v3;
    let k185 = Ty(NODE_BASE + 24);
    let k186 = v11;
    let k187 = c133[0];
    let k188 = v3;
    let k189 = c55[0];
    let k190 = v3;
    let k191 = c55[1];
    let k192 = v11;
    let k193 = Ty(NODE_BASE + 25);
    let k194 = v11;
    let k195 = Ty(NODE_BASE + 26);
    let k196 = v3;
    let k197 = Ty(NODE_BASE + 14);
    let k198 = v3;
    let k199 = Ty(NODE_BASE + 15);
    let k200 = v11;
    let k201 = Ty(NODE_BASE + 27);
    let k202 = v3;
    let k203 = Ty(NODE_BASE + 27);
    let k204 = v11;
    let k205 = Ty(NODE_BASE + 28);
    let k206 = v11;
    let k207 = Ty(NODE_BASE + 29);
    let k208 = v3;
    let k209 = c178[0];
    let k210 = v3;
    let k211 = c178[0];
    let k212 = v11;
    let k213 = Ty(NODE_BASE + 16);
    let k214 = v3;
    let k215 = Ty(NODE_BASE + 16);
    let k216 = v11;
    let k217 = c44[0];
    let k218 = v3;
    let k219 = c55[0];
    let k220 = v3;
    let k221 = c55[1];
    let k222 = v11;
    let k223 = Ty(NODE_BASE + 3);
    let k224 = v3;
    let k225 = Ty(NODE_BASE + 17);
    let k226 = v11;
    let k227 = c124[0];
    let k228 = v11;
    let k229 = c124[1];
    let k230 = v3;
    let k231 = Ty(NODE_BASE + 5);
    let k232 = v3;
    let k233 = Ty(NODE_BASE + 18);
    let k234 = v11;
    let k235 = c133[0];
    let k236 = v3;
    let k237 = c102[0];
    let k238 = v3;
    let k239 = c124[0];
    let k240 = v11;
    let k241 = c124[1];
    let k242 = v3;
    let k243 = Ty(NODE_BASE + 19);
    let k244 = v11;
    let k245 = Ty(NODE_BASE + 20);
    let k246 = v3;
    let k247 = c124[0];
    let k248 = v11;
    let k249 = c124[1];
    let k250 = v3;
    let k251 = Ty(NODE_BASE + 19);
    let k252 = v11;
    let k253 = Ty(NODE_BASE + 20);
    let k254 = v3;
    let k255 = c44[0];
    let k256 = v3;
    let k257 = c55[0];
    let k258 = v3;
    let k259 = c55[1];
    let k260 = v11;
    let k261 = Ty(NODE_BASE + 7);
    let k262 = v3;
    let k263 = Ty(NODE_BASE + 21);
    let k264 = v11;
    let k265 = c178[0];
    let k266 = v3;
    let k267 = c178[0];
    let k268 = v11;
    let k269 = Ty(NODE_BASE + 9);
    let k270 = v3;
    let k271 = Ty(NODE_BASE + 22);
    let k272 = v11;
    let k273 = c55[0];
    let k274 = v3;
    let k275 = c178[0];
    let k276 = v3;
    let k286 = v285;
    let k287 = v3;
    let k298 = v297;
    let k299 = v3;
    let k300 = c133[0];
    let k301 = v3;
    let k302 = c55[0];
    let k303 = v3;
    let k304 = Ty(NODE_BASE + 10);
    let k305 = v3;
    let k306 = Ty(NODE_BASE + 23);
    let k307 = v11;
    let k308 = c133[0];
    let k309 = v3;
    let k310 = c178[0];
    let k311 = v11;
    let k312 = c55[0];
    let k313 = v3;
    let k314 = c124[0];
    let k315 = v11;
    let k316 = c124[1];
    let k317 = v3;
    let k318 = Ty(NODE_BASE + 11);
    let k319 = v3;
    let k320 = Ty(NODE_BASE + 24);
    let k321 = v11;
    let k322 = c133[0];
    let k323 = v3;
    let k324 = c55[0];
    let k325 = v3;
    let k326 = c55[1];
    let k327 = v11;
    let k328 = c124[0];
    let k329 = v11;
    let k330 = c124[1];
    let k331 = v3;
    let k332 = Ty(NODE_BASE + 25);
    let k333 = v11;
    let k334 = Ty(NODE_BASE + 26);
    let k335 = v3;
    let k336 = c178[0];
    let k337 = v3;
    let k338 = c178[0];
    let k339 = v11;
    let k340 = Ty(NODE_BASE + 25);
    let k341 = v11;
    let k342 = Ty(NODE_BASE + 26);
    let k343 = v3;
    let k344 = c178[0];
    let k345 = v3;
    let k346 = c178[0];
    let k347 = v11;
    let k348 = Ty(NODE_BASE + 27);
    let k349 = v3;
    let k350 = Ty(NODE_BASE + 27);
    let k351 = v11;
    let k352 = c124[0];
    let k353 = v11;
    let k354 = c124[1];
    let k355 = v3;
    let k356 = Ty(NODE_BASE + 28);
    let k357 = v11;
    let k358 = Ty(NODE_BASE + 29);
    let k359 = v3;
    let k360 = c124[0];
    let k361 = v11;
    let k362 = c124[1];
    let k363 = v3;
    let k364 = Ty(NODE_BASE + 28);
    let k365 = v11;
    let k366 = Ty(NODE_BASE + 29);
    let k367 = v3;
    let mut d0 = Descr::none();
    d0.brands = Descr::unbranded().brands;
    d0.lists.push(Conj {
        pos: vec![ListSig {
            empty: false,
            cons: Some(ConsSig::homogeneous(k1, k4)),
        }],
        neg: vec![],
    });
    d0.lists.push(Conj {
        pos: vec![ListSig {
            empty: false,
            cons: Some(ConsSig::homogeneous(k5, k6)),
        }],
        neg: vec![],
    });
    d0.lists.push(Conj {
        pos: vec![ListSig {
            empty: false,
            cons: Some(ConsSig::homogeneous(k7, k8)),
        }],
        neg: vec![],
    });
    d0.lists.push(Conj {
        pos: vec![ListSig {
            empty: false,
            cons: Some(ConsSig::homogeneous(k9, k12)),
        }],
        neg: vec![],
    });
    let mut d1 = Descr::none();
    d1.brands = Descr::unbranded().brands;
    d1.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k13, k14)),
        }],
        neg: vec![],
    });
    d1.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k15, k16)),
        }],
        neg: vec![],
    });
    let mut d2 = Descr::none();
    d2.brands = Descr::unbranded().brands;
    d2.basic = BasicBits(3);
    d2.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k17, k18)),
        }],
        neg: vec![],
    });
    d2.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k19, k20)),
        }],
        neg: vec![],
    });
    let mut d3 = Descr::none();
    d3.brands = Descr::unbranded().brands;
    d3.basic = BasicBits(2);
    d3.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k21, k22)),
        }],
        neg: vec![],
    });
    d3.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k23, k24)),
        }],
        neg: vec![],
    });
    d3.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k56, k57)),
        }],
        neg: vec![],
    });
    let mut d4 = Descr::none();
    d4.brands = Descr::unbranded().brands;
    d4.lists.push(Conj {
        pos: vec![ListSig {
            empty: false,
            cons: Some(ConsSig::homogeneous(k58, k59)),
        }],
        neg: vec![],
    });
    d4.lists.push(Conj {
        pos: vec![ListSig {
            empty: false,
            cons: Some(ConsSig::homogeneous(k60, k61)),
        }],
        neg: vec![],
    });
    d4.lists.push(Conj {
        pos: vec![ListSig {
            empty: false,
            cons: Some(ConsSig::homogeneous(k62, k63)),
        }],
        neg: vec![],
    });
    let mut d5 = Descr::none();
    d5.brands = Descr::unbranded().brands;
    d5.basic = BasicBits(2);
    d5.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k64, k65)),
        }],
        neg: vec![],
    });
    d5.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k66, k67)),
        }],
        neg: vec![],
    });
    d5.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k134, k135)),
        }],
        neg: vec![],
    });
    d5.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k136, k137)),
        }],
        neg: vec![],
    });
    let mut d6 = Descr::none();
    d6.brands = Descr::unbranded().brands;
    d6.basic = BasicBits(1);
    d6.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k138, k139)),
        }],
        neg: vec![],
    });
    d6.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k140, k141)),
        }],
        neg: vec![],
    });
    let mut d7 = Descr::none();
    d7.brands = Descr::unbranded().brands;
    d7.basic = BasicBits(2);
    d7.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k142, k143)),
        }],
        neg: vec![],
    });
    d7.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k144, k145)),
        }],
        neg: vec![],
    });
    d7.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k146, k147)),
        }],
        neg: vec![],
    });
    let mut d8 = Descr::none();
    d8.brands = Descr::unbranded().brands;
    d8.lists.push(Conj {
        pos: vec![ListSig {
            empty: false,
            cons: Some(ConsSig::homogeneous(k148, k149)),
        }],
        neg: vec![],
    });
    d8.lists.push(Conj {
        pos: vec![ListSig {
            empty: false,
            cons: Some(ConsSig::homogeneous(k150, k151)),
        }],
        neg: vec![],
    });
    d8.lists.push(Conj {
        pos: vec![ListSig {
            empty: false,
            cons: Some(ConsSig::homogeneous(k152, k153)),
        }],
        neg: vec![],
    });
    d8.lists.push(Conj {
        pos: vec![ListSig {
            empty: false,
            cons: Some(ConsSig::homogeneous(k154, k155)),
        }],
        neg: vec![],
    });
    let mut d9 = Descr::none();
    d9.brands = Descr::unbranded().brands;
    d9.basic = BasicBits(2);
    d9.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k156, k157)),
        }],
        neg: vec![],
    });
    d9.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k158, k159)),
        }],
        neg: vec![],
    });
    d9.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k160, k161)),
        }],
        neg: vec![],
    });
    let mut d10 = Descr::none();
    d10.brands = Descr::unbranded().brands;
    d10.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k162, k163)),
        }],
        neg: vec![],
    });
    d10.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k164, k165)),
        }],
        neg: vec![],
    });
    d10.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k166, k167)),
        }],
        neg: vec![],
    });
    d10.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k179, k180)),
        }],
        neg: vec![],
    });
    d10.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k181, k182)),
        }],
        neg: vec![],
    });
    let mut d11 = Descr::none();
    d11.brands = Descr::unbranded().brands;
    d11.basic = BasicBits(2);
    d11.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k183, k184)),
        }],
        neg: vec![],
    });
    d11.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k185, k186)),
        }],
        neg: vec![],
    });
    d11.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k187, k188)),
        }],
        neg: vec![],
    });
    d11.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k189, k190)),
        }],
        neg: vec![],
    });
    d11.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k191, k192)),
        }],
        neg: vec![],
    });
    let mut d12 = Descr::none();
    d12.brands = Descr::unbranded().brands;
    d12.basic = BasicBits(1);
    d12.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k193, k194)),
        }],
        neg: vec![],
    });
    d12.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k195, k196)),
        }],
        neg: vec![],
    });
    let mut d13 = Descr::none();
    d13.brands = Descr::unbranded().brands;
    d13.basic = BasicBits(1);
    d13.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k197, k198)),
        }],
        neg: vec![],
    });
    d13.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k199, k200)),
        }],
        neg: vec![],
    });
    let mut d14 = Descr::none();
    d14.brands = Descr::unbranded().brands;
    d14.basic = BasicBits(3);
    d14.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k201, k202)),
        }],
        neg: vec![],
    });
    d14.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k203, k204)),
        }],
        neg: vec![],
    });
    let mut d15 = Descr::none();
    d15.brands = Descr::unbranded().brands;
    d15.basic = BasicBits(1);
    d15.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k205, k206)),
        }],
        neg: vec![],
    });
    d15.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k207, k208)),
        }],
        neg: vec![],
    });
    let mut d16 = Descr::none();
    d16.brands = Descr::unbranded().brands;
    d16.basic = BasicBits(3);
    d16.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k209, k210)),
        }],
        neg: vec![],
    });
    d16.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k211, k212)),
        }],
        neg: vec![],
    });
    d16.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k213, k214)),
        }],
        neg: vec![],
    });
    d16.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k215, k216)),
        }],
        neg: vec![],
    });
    let mut d17 = Descr::none();
    d17.brands = Descr::unbranded().brands;
    d17.basic = BasicBits(3);
    d17.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k217, k218)),
        }],
        neg: vec![],
    });
    d17.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k219, k220)),
        }],
        neg: vec![],
    });
    d17.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k221, k222)),
        }],
        neg: vec![],
    });
    d17.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k223, k224)),
        }],
        neg: vec![],
    });
    d17.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k225, k226)),
        }],
        neg: vec![],
    });
    let mut d18 = Descr::none();
    d18.brands = Descr::unbranded().brands;
    d18.basic = BasicBits(3);
    d18.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k227, k228)),
        }],
        neg: vec![],
    });
    d18.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k229, k230)),
        }],
        neg: vec![],
    });
    d18.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k231, k232)),
        }],
        neg: vec![],
    });
    d18.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k233, k234)),
        }],
        neg: vec![],
    });
    d18.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k235, k236)),
        }],
        neg: vec![],
    });
    d18.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k237, k238)),
        }],
        neg: vec![],
    });
    let mut d19 = Descr::none();
    d19.brands = Descr::unbranded().brands;
    d19.basic = BasicBits(1);
    d19.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k239, k240)),
        }],
        neg: vec![],
    });
    d19.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k241, k242)),
        }],
        neg: vec![],
    });
    d19.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k243, k244)),
        }],
        neg: vec![],
    });
    d19.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k245, k246)),
        }],
        neg: vec![],
    });
    let mut d20 = Descr::none();
    d20.brands = Descr::unbranded().brands;
    d20.basic = BasicBits(3);
    d20.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k247, k248)),
        }],
        neg: vec![],
    });
    d20.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k249, k250)),
        }],
        neg: vec![],
    });
    d20.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k251, k252)),
        }],
        neg: vec![],
    });
    d20.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k253, k254)),
        }],
        neg: vec![],
    });
    let mut d21 = Descr::none();
    d21.brands = Descr::unbranded().brands;
    d21.basic = BasicBits(3);
    d21.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k255, k256)),
        }],
        neg: vec![],
    });
    d21.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k257, k258)),
        }],
        neg: vec![],
    });
    d21.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k259, k260)),
        }],
        neg: vec![],
    });
    d21.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k261, k262)),
        }],
        neg: vec![],
    });
    d21.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k263, k264)),
        }],
        neg: vec![],
    });
    let mut d22 = Descr::none();
    d22.brands = Descr::unbranded().brands;
    d22.basic = BasicBits(3);
    d22.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k265, k266)),
        }],
        neg: vec![],
    });
    d22.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k267, k268)),
        }],
        neg: vec![],
    });
    d22.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k269, k270)),
        }],
        neg: vec![],
    });
    d22.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k271, k272)),
        }],
        neg: vec![],
    });
    d22.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k273, k274)),
        }],
        neg: vec![],
    });
    let mut d23 = Descr::none();
    d23.brands = Descr::unbranded().brands;
    d23.basic = BasicBits(1);
    d23.lists.push(Conj {
        pos: vec![ListSig {
            empty: false,
            cons: Some(ConsSig::homogeneous(k275, k276)),
        }],
        neg: vec![
            ListSig {
                empty: false,
                cons: Some(ConsSig::homogeneous(k286, k287)),
            },
            ListSig {
                empty: false,
                cons: Some(ConsSig::homogeneous(k298, k299)),
            },
            ListSig {
                empty: false,
                cons: Some(ConsSig::homogeneous(k300, k301)),
            },
            ListSig {
                empty: false,
                cons: Some(ConsSig::homogeneous(k302, k303)),
            },
        ],
    });
    d23.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k304, k305)),
        }],
        neg: vec![],
    });
    d23.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k306, k307)),
        }],
        neg: vec![],
    });
    d23.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k308, k309)),
        }],
        neg: vec![],
    });
    d23.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k310, k311)),
        }],
        neg: vec![],
    });
    d23.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k312, k313)),
        }],
        neg: vec![],
    });
    let mut d24 = Descr::none();
    d24.brands = Descr::unbranded().brands;
    d24.basic = BasicBits(3);
    d24.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k314, k315)),
        }],
        neg: vec![],
    });
    d24.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k316, k317)),
        }],
        neg: vec![],
    });
    d24.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k318, k319)),
        }],
        neg: vec![],
    });
    d24.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k320, k321)),
        }],
        neg: vec![],
    });
    d24.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k322, k323)),
        }],
        neg: vec![],
    });
    d24.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k324, k325)),
        }],
        neg: vec![],
    });
    d24.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k326, k327)),
        }],
        neg: vec![],
    });
    let mut d25 = Descr::none();
    d25.brands = Descr::unbranded().brands;
    d25.basic = BasicBits(1);
    d25.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k328, k329)),
        }],
        neg: vec![],
    });
    d25.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k330, k331)),
        }],
        neg: vec![],
    });
    d25.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k332, k333)),
        }],
        neg: vec![],
    });
    d25.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k334, k335)),
        }],
        neg: vec![],
    });
    let mut d26 = Descr::none();
    d26.brands = Descr::unbranded().brands;
    d26.basic = BasicBits(3);
    d26.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k336, k337)),
        }],
        neg: vec![],
    });
    d26.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k338, k339)),
        }],
        neg: vec![],
    });
    d26.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k340, k341)),
        }],
        neg: vec![],
    });
    d26.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k342, k343)),
        }],
        neg: vec![],
    });
    let mut d27 = Descr::none();
    d27.brands = Descr::unbranded().brands;
    d27.basic = BasicBits(3);
    d27.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k344, k345)),
        }],
        neg: vec![],
    });
    d27.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k346, k347)),
        }],
        neg: vec![],
    });
    d27.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k348, k349)),
        }],
        neg: vec![],
    });
    d27.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k350, k351)),
        }],
        neg: vec![],
    });
    let mut d28 = Descr::none();
    d28.brands = Descr::unbranded().brands;
    d28.basic = BasicBits(1);
    d28.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k352, k353)),
        }],
        neg: vec![],
    });
    d28.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k354, k355)),
        }],
        neg: vec![],
    });
    d28.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k356, k357)),
        }],
        neg: vec![],
    });
    d28.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k358, k359)),
        }],
        neg: vec![],
    });
    let mut d29 = Descr::none();
    d29.brands = Descr::unbranded().brands;
    d29.basic = BasicBits(3);
    d29.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k360, k361)),
        }],
        neg: vec![],
    });
    d29.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k362, k363)),
        }],
        neg: vec![],
    });
    d29.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k364, k365)),
        }],
        neg: vec![],
    });
    d29.lists.push(Conj {
        pos: vec![ListSig {
            empty: true,
            cons: Some(ConsSig::homogeneous(k366, k367)),
        }],
        neg: vec![],
    });
    let nodes = vec![
        d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23,
        d24, d25, d26, d27, d28, d29,
    ];
    let roots = vec![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];

    (types, System { nodes, roots })
}

/// The most questions the solve of the system above may ask. Without kept
/// answers it asks 7,310,572; the system holds about a thousand distinct ones.
/// Keeping a decided answer about the settle's nodes only until its root
/// question closes, it asks 9,776; keeping it until the settle ends, 6,814.
/// With each meet of a set of types built once, a type met again adds no
/// question and a set met in another order has the same spelling: 6,704.
/// 177 of them are the containment checks of 30 recursive unions that would
/// otherwise intern a new id (`Types::recursive_union_standing_operand`).
/// One node of the system carries a clause with four negatives that its five
/// siblings give back (`axis::drop_negatives_given_back`): asking costs 713
/// questions, 672 of them one exact union containment, and the node left
/// with one spelling saves 349 later: 7,068.
const QUESTIONS_ASKED_AT_MOST: u64 = 7_068;

#[test]
fn a_question_answered_once_is_not_asked_again_while_its_root_is_open() {
    let (mut t, sys) = system();
    let _ = t.settle(sys.nodes);
    let asked = t.interner.recursion.questions_asked();
    assert!(asked <= QUESTIONS_ASKED_AT_MOST, "the solve asked {asked} questions");
}

#[test]
fn every_answer_the_solve_keeps_is_the_answer_decided_again_from_nothing() {
    let (mut t, sys) = system();
    t.interner.recursion.check_kept_answers();
    let _ = t.settle(sys.nodes);
    let (checked, differing) = t.interner.recursion.kept_answers_checked();
    assert!(checked > 0, "the solve kept no answer to check");
    assert_eq!(
        differing, 0,
        "{differing} of {checked} kept answers differ from a fresh decision"
    );
}

#[test]
fn an_answer_about_a_settles_nodes_is_reused_until_the_settle_ends() {
    let (mut t, sys) = system();
    let _ = t.settle(sys.nodes);
    let answers = t.interner.recursion.settle_answers();
    assert!(
        answers.kept > 0,
        "the settle kept no answer about its nodes: {answers:?}"
    );
    assert!(
        answers.reused > 0,
        "no question about the nodes was answered again from a kept answer: {answers:?}"
    );
    assert_eq!(
        t.interner.recursion.settle_answers_held(),
        0,
        "an answer about the settle's nodes outlived the settle, whose node ids are taken back"
    );
}

#[test]
fn an_answer_whose_assumption_failed_is_not_kept_for_the_settle() {
    let (mut t, sys) = system();
    t.interner.recursion.check_kept_answers();
    let _ = t.settle(sys.nodes);
    let answers = t.interner.recursion.settle_answers();
    assert!(
        answers.discarded > 0,
        "no answer about the nodes rested on an assumption that failed, so this case shows nothing: {answers:?}"
    );
    assert!(
        answers.reused > 0,
        "no kept answer about the nodes was checked: {answers:?}"
    );
    let (checked, differing) = t.interner.recursion.kept_answers_checked();
    assert_eq!(
        differing, 0,
        "{differing} of {checked} kept answers differ from a fresh decision"
    );
}

#[test]
fn the_meet_of_a_set_of_types_is_built_once() {
    let (mut t, sys) = system();
    let _ = t.settle(sys.nodes);
    let meets = &t.interner.meets;
    let sets = meets.sets_built.borrow().len();
    assert!(sets > 0, "the settle met no set of types, so this case shows nothing");
    assert_eq!(
        meets.builds.get(),
        sets,
        "a meet was built again for a set of types already met"
    );
}

#[test]
fn a_meet_over_a_settles_nodes_does_not_outlive_the_settle() {
    let (mut t, sys) = system();
    let _ = t.settle(sys.nodes);
    assert_eq!(
        t.interner.meets.settling_held(),
        0,
        "a meet over the settle's nodes is still held after their ids were taken back"
    );
}
