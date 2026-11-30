import sys,re,glob,collections
def scan(path):
    s=open(path,errors='ignore').read()
    out=[]; i=0; n=len(s); stack=[]  # (kind,start,commas,has_content, line)
    line=1
    while i<n:
        c=s[i]
        if c=='\n': line+=1
        if c=='#' : 
            while i<n and s[i]!='\n': i+=1
            continue
        if c=='"':
            if s.startswith('"""',i):
                j=s.find('"""',i+3); j=n if j<0 else j+3
                line+=s.count('\n',i,j); i=j; continue
            i+=1
            while i<n and s[i]!='"':
                if s[i]=='\\': i+=1
                if i<n and s[i]=='\n': line+=1
                i+=1
            i+=1; continue
        if c in '([{':
            stack.append([c,line,0,False])
        elif c in ')]}':
            if stack:
                k=stack.pop()
                if k[0]=='[':
                    items=k[2]+(1 if k[3] else 0)
                    out.append((items,k[1]))
                elif stack: pass
        elif c==',' and stack:
            stack[-1][2]+=1; stack[-1][3]=True
        elif not c.isspace() and stack:
            stack[-1][3]=True
        i+=1
    return out
res=[]
for pat in sys.argv[1:]:
    for f in glob.glob(pat,recursive=True):
        for items,l in scan(f): res.append((items,f,l))
res.sort(reverse=True)
for r in res[:12]: print(r)
b=collections.Counter()
for items,_,_ in res:
    b['1' if items<=1 else '2' if items==2 else '3-9' if items<10 else '10-99' if items<100 else '100-299' if items<300 else '300+']+=1
print(dict(b), 'total',len(res))
