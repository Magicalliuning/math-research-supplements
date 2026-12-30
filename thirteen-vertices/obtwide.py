"""Last chord obtuse, retaining the original four groups up to 2324."""
from ordered import *
TOKEN='222-333-222-444'
LEVELS,K0=read_table(TOKEN)
def small(box,turn):
    return span_angle(box[1],box[2],turns(turn)[1])[1]<=RIGHT
class Wide(family(LEVELS)):
    def __init__(self,box,k,s):
        self.skip=small(box,s)
        super().__init__(box,k,s)
    def cap(self,a,b):
        if self.skip:return False
        return super().cap(a,b)
def read(f):
    install_globe()
    run(K0,f,False,Wide,start=initial(K0))
if __name__=='__main__':
    op,name=sys.argv[1:]
    if op!='replay':raise ValueError('operation')
    with open(name,encoding='ascii',newline='') as f:read(f)
