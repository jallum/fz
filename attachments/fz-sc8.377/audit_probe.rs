use fz_types::Types;
fn main() {
    let mut t = Types::new();
    let a=t.atom_lit("a"); let b=t.atom_lit("b"); let c=t.atom_lit("c");
    let pair=t.tuple(&[a,a]); let bb=t.tuple(&[b,b]); let bc=t.tuple(&[b,c]);
    let top=t.tuple_top();
    let any=t.any(); let row=t.tuple(&[a,any]); let any_except_bb=t.difference(top,row);
    let ty=t.union(any_except_bb,pair);
    let proj=t.tuple_projections(&ty,2);
    println!("mixed tuple {} allows bc={} projects {},{}",t.display(&ty),t.is_subtype(&bc,&ty),t.display(&proj[0]),t.display(&proj[1]));
    let ab=t.union(a,b); let universe=t.tuple(&[ab,ab]);
    let pairs=[pair,t.tuple(&[a,b]),t.tuple(&[b,a]),bb];
    let mut wrong=0; let mut imprecise=0;
    for mask in 0..15 {
        let mut rest=universe;
        for (i,p) in pairs.iter().enumerate() { if mask & (1<<i)!=0 { rest=t.difference(rest,*p); } }
        let fields=t.tuple_projections(&rest,2);
        for (j,p) in pairs.iter().enumerate() {
            assert_eq!(t.is_subtype(p,&rest),mask & (1<<j)==0);
        }
        for (i,field) in fields.iter().enumerate() {
            for (j,v) in [a,b].iter().enumerate() {
                let expected=(0..4).any(|k| mask & (1<<k)==0 && (if i==0 {k/2} else {k%2})==j);
                match (expected,t.is_subtype(v,field)) {
                    (true,false)=>wrong+=1,(false,true)=>{imprecise+=1;println!("extra mask={mask} coord={i} atom={j}");},_=>()
                }
            }
        }
    }
    println!("finite tuples missing={wrong} extra={imprecise}");
}
