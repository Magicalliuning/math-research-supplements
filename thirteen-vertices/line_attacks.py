"""Alternative malformed coverage paths. Keep the five-dimensional partition and modify leaves."""
from mixed import *

def tests(k,text):
    data=text.splitlines(keepends=True)
    i=next(i for i,r in enumerate(data) if ',' in r)
    j=next(i for i,r in enumerate(data) if r.startswith('S '))
    def change(index,code):
        return ''.join(data[:index]+[code+'\n']+data[index+1:])
    def edit(key,z):
        if z==text:raise ValueError('unchanged input')
        try:
            with redirect_stdout(StringIO()):check(k,StringIO(z))
        except ValueError:print('REJECT',key)
        else:raise ValueError('accepted '+key)
    for name,content in [('empty',''),('angle','A 0 360\n'+text),('negative',change(0,'A -1 3')),('turn',change(j,'S 0 4')),('dimension',change(0,'A 77 8')),('open',change(i,'open')),('radial',change(i,'L radial' if data[i].startswith('L ') else 'radial')),('bad_marker',change(i,'W '+data[i].strip())),('large_radius',change(i,'L 1,100000001,1,core')),('axis',change(i,'1,0,99,core')),('mode',change(i,'L 1,0,1,point')),('only_prefix',''.join(data[:i])),('extra_action',change(i,data[i].strip()+';1,0,1,core')),('crlf',text.replace('\n','\r\n',1))]:
        edit(name,content)
    print('negative',14)
if __name__=='__main__':
    tests(tuple(map(int,sys.argv[1])),Path(sys.argv[2]).read_bytes().decode('ascii'))
