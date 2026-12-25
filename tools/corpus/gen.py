"""One random valid program per seed: `gen.py SEED` prints it.

State: bits, a mode (closed small set), one or two stacks. Clauses reset, push, pop, swap; pushes go
through a helper that may also return the seed, or are written at the call.
Cannot produce: receive, protocols, structs, exceptions, guards on stack values, growth of the mode
itself beyond one wrapper, non-tail recursion except through `up`.

The standing corpus is seeds 1-400 of this generator. Any change to it changes which program a seed
names, so `corpus.py record` must be run again and its table committed with it."""
import random,sys
def make(seed):
    r=random.Random(seed); n=r.choice([1,1,2,2,3]); st=['s','t','u'][:n]
    modes=r.sample(['{1}','{"s"}',':b','[:c]','{:d, 1}','"g"','7','[1]'],r.choice([2,2,3,4]))
    seeds=[r.choice([':nil_','[]','[:z]','{:e}','0']) for _ in st]
    def wrap(x,others):
        o=r.choice(others)
        return r.choice(['{:x, %s}','{:y, %s}','[%s]','[:a | %s]','{%s, :q}','{:x, [%s]}','%%{k: %s}','{:x, {:y, %s}}','[%s, :w]','{m, %s}','[m | %s]','{:z, m, %s}'])%x if r.random()<.75 else r.choice(['{%s, %s}','[%s | %s]','{:w, %s, %s}','[%s, %s]','{:x, {%s, :v}, %s}'])%(x,o)
    chars=list('abcdefghijklmnop'); cl=[]; hs=[]; args=', '.join(['m']+st)
    def helper(expr,i):
        k=len(hs); h=[f'  def h{k}(<<"{r.choice("abcd")}", _::bits>>, {args}), do: {r.choice([seeds[i],seeds[i],st[i],wrap(st[i],st)])}',f'  def h{k}(_, {args}), do: {expr}']; hs.append(h); return f'h{k}(r, {args})'
    used=[]
    for m in modes[1:]:
        c=chars.pop(0); used.append(c); new=[seeds[i] if r.random()<.85 else r.choice(st) for i in range(n)]
        cl.append(f'  def f(<<"{c}", r::bits>>, _m, {", ".join(("_" if x not in new else "")+x for x in st)}), do: f(r, {m}, {", ".join(new)})')
    for _ in range(r.choice([1,1,2,2,3,4])):
        c=chars.pop(0); used.append(c); new=[]
        for i,x in enumerate(st):
            p=r.random(); src=x if r.random()<.75 else r.choice(st)
            if p<.2: new.append(src)
            else:
                e=wrap(src,st); new.append(helper(e,i) if r.random()<.6 else e)
        m='m' if r.random()<.9 else r.choice(modes)
        cl.append(f'  def f(<<"{c}", r::bits>>, m, {", ".join(st)}), do: f(r, {m}, {", ".join(new)})')
    if r.random()<.3:
        c=chars.pop(0); used.append(c)
        cl.append(f'  def f(<<"{c}", r::bits>>, m, {{:x, {", ".join(st)}}}), do: f(r, m, {", ".join(st)})' if n==1 else f'  def f(<<"{c}", r::bits>>, m, {{:x, _}}, {", ".join(st[1:])}), do: f(r, m, {seeds[0]}, {", ".join(st[1:])})')
        cl.append(f'  def f(<<"{c}", r::bits>>, m, {", ".join(st)}), do: f(r, m, {", ".join(st)})')
    if r.random()<.25:
        c=chars.pop(0); used.append(c); x=r.choice(st)
        cl.append(f'  def f(<<"{c}", r::bits>>, m, {", ".join(st)}), do: f(r, m, {", ".join("up(r, %s)"%y if y==x else y for y in st)})')
        hs.append([f'  def up(<<_, r::bits>>, x), do: {wrap("up(r, x)",["x"]).replace("m,","1,").replace("[m |","[1 |")}','  def up(<<>>, x), do: x'])
    if r.random()<.3 and len(cl)>2:   # second function of the same shape
        cl=[c if r.random()<.5 else c.replace('do: f(','do: g(') for c in cl]
        cl+=[f'  def f(<<>>, {args}), do: {{{args}}}']+[c.replace('def f(','def g(').replace('do: f(','do: @(').replace('do: g(','do: f(').replace('do: @(','do: g(') for c in cl]+[f'  def g(<<>>, {args}), do: {{{args}}}']
    else: cl+=[f'  def f(<<>>, {args}), do: {{{args}}}']
    s=''.join(r.choice(used) for _ in range(8))
    return 'defmodule M do\n'+'\n'.join(cl+[l for h in hs for l in h])+f'\nend\nIO.inspect(M.f("{s}", {", ".join([modes[0]]+seeds)}))\n'
if __name__=='__main__': print(make(int(sys.argv[1])),end='')
