#[cfg(test)]
mod tests {
use fz_types::Types;
#[test]
fn forgetting_heads_must_contain_the_input() {
 let mut t=Types::new();
 let a=t.atom_lit("a"); let b=t.atom_lit("b"); let ab=t.union(a,b);
 let x=t.atom_lit("x"); let y=t.atom_lit("y"); let xy=t.union(x,y);
 let all=t.cons(ab,xy); let xs=t.cons(ab,x); let cut=t.cons(a,xs);
 let source=t.difference(all,cut); let witness=t.cons(b,x);
 assert!(t.is_subtype(&witness,&source));
 let wide=t.forget_list_heads(&source);
 assert!(t.is_subtype(&witness,&wide),"legal [b | x] lost: {} -> {}",t.display(&source),t.display(&wide));
}
#[test]
fn two_terminator_cuts_eliminate_one_head() {
 let mut t=Types::new();
 let a=t.atom_lit("a"); let b=t.atom_lit("b"); let ab=t.union(a,b);
 let x=t.atom_lit("x"); let y=t.atom_lit("y"); let xy=t.union(x,y);
 let all=t.cons(ab,xy); let xs=t.cons(ab,x); let ys=t.cons(ab,y);
 let ax=t.cons(a,xs); let ay=t.cons(a,ys);
 let s=t.difference(all,ax); let s=t.difference(s,ay);
 let actual=t.list_head_type(&s);
 assert!(t.is_equivalent(&actual,&b),"only b survives, got {}",t.display(&actual));
}
}
