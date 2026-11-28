# usage: trace.py BIN BPSYM SKIP MAXSTEPS [ARGS...]
# Runs BIN with ARGS, breaks on BPSYM (nth hit = SKIP+1), then single-steps until the
# second half of the recording holds ITERATIONS complete iterations of BPSYM's function,
# and prints one of them, annotated. MAXSTEPS caps the stepping; reaching it first is an error.
import sys,subprocess,re,bisect
sys.path.insert(0,subprocess.check_output(["lldb","-P"]).decode().strip())
import lldb
binp,sym,skip,maxsteps=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4])
args=sys.argv[5:]
# static tables
nm=subprocess.check_output(["nm","-n",binp]).decode().splitlines()
syms=[]
for l in nm:
    p=l.split(None,2)
    if len(p)==3 and p[1] in "tT": syms.append((int(p[0],16),p[2]))
addrs=[a for a,_ in syms]
dis={}
out=subprocess.check_output(["objdump","-d","--no-show-raw-insn",binp]).decode().splitlines()
for l in out:
    m=re.match(r"\s*([0-9a-f]+):\s+(.*)",l)
    if m: dis[int(m.group(1),16)]=m.group(2).strip()
def symof(a):
    i=bisect.bisect_right(addrs,a)-1
    if i<0: return "?"
    n=syms[i][1]
    return "%s+%#x"%(n,a-syms[i][0])
dbg=lldb.SBDebugger.Create(); dbg.SetAsync(False)
t=dbg.CreateTarget(binp)
bp=t.BreakpointCreateBySBAddress(t.GetModuleAtIndex(0).ResolveFileAddress(int(sym,16))) if sym.startswith("0x") else t.BreakpointCreateByName(sym)
proc=t.LaunchSimple(args,None,".")
for i in range(skip+1):
    if proc.GetState()!=lldb.eStateStopped: print("trace.py: the program exited before hit %d of %s"%(i+1,sym),file=sys.stderr); sys.exit(2)
    if i<skip: proc.Continue()
th=proc.GetSelectedThread()
start=th.GetFrameAtIndex(0).GetPC()
o=subprocess.check_output(["otool","-l",binp]).decode()
mm=re.search(r"sectname __text\n\s+segname __TEXT\n\s+addr (0x[0-9a-f]+)\n\s+size (0x[0-9a-f]+)",o)
tend=int(mm.group(1),16)+int(mm.group(2),16)
ext={}
pcs=[start]
fn=symof(start).split("+")[0]
ITERATIONS=3
CHUNK=2000

def fail(why):
    print("trace.py: %s"%why,file=sys.stderr); proc.Kill(); sys.exit(2)

def iterations(pcs):
    """Complete iterations in the second half of the recording, as (start, end) index
    pairs between successive visits to the anchor: the instruction of the loop function
    visited least often, but at least ITERATIONS+1 times there."""
    half=len(pcs)//2
    cnt=collections.Counter(p for p in pcs[half:] if symof(p).startswith(fn+"+"))
    seen=[c for c in cnt.values() if c>ITERATIONS]
    if not seen: return []
    least=min(seen)
    anchor=next(p for p in pcs[half:] if cnt[p]==least)
    idx=[i for i in range(half,len(pcs)) if pcs[i]==anchor]
    return list(zip(idx,idx[1:]))

import collections
found=[]
exited=False
while len(pcs)<=maxsteps and not found:
    for _ in range(min(CHUNK,maxsteps+1-len(pcs))):
        th.StepInstruction(False)
        if proc.GetState()!=lldb.eStateStopped: exited=True; break
        pc=th.GetFrameAtIndex(0).GetPC()
        pcs.append(pc)
        if pc>=tend and pc not in ext:
            f=th.GetFrameAtIndex(0); ext[pc]=(f.GetSymbol().GetName() or "?")+"+EXT"
    found=iterations(pcs)
    if exited: break
if not found:
    why="the program exited" if exited else "MAXSTEPS (%d) was reached"%maxsteps
    fail("%s before the second half of %d steps held %d complete iterations of %s; "
         "raise MAXSTEPS or run the loop longer"%(why,len(pcs),ITERATIONS,fn))
# Steady state is the most common iteration length: an iteration that also refills a
# block or runs a collection is longer, and is reported but not printed.
lengths=[e-b for b,e in found]
steady=collections.Counter(lengths).most_common(1)[0][0]
b,e=[r for r in found if r[1]-r[0]==steady][-1]
print("ITERATIONS",*lengths,file=sys.stderr)
pcs=pcs[b:e]
for pc in pcs:
    print("%x  %-48s %s"%(pc,dis.get(pc,"??"),ext[pc] if pc in ext else symof(pc)))
print("TOTAL",len(pcs),file=sys.stderr)
proc.Kill()
