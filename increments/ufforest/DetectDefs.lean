import FourAction
namespace ForestWords.Four

def probe2 (x : Vec) (i j : Contact) := defect (push j (push i x))
def high (x : Vec) (i j : Contact) :=
  defect (add j (push i x)) - defect (push i x) - probe2 x i j
def mixed (x : Vec) (i j : Contact) :=
  defect (add j (add i x)) - defect (add i x) - defect (add j x) + defect x
def first (x : Vec) (i : Contact) :=
  defect (add i x) - defect x - defect (push i x)

def probes (x : Vec) : Fin 12 → ℤ :=
  ![probe2 x 1 4, high x 1 4, high x 4 1, high x 2 3, high x 3 2,
    defect (push 1 x),defect (push 2 x),defect (push 3 x),defect (push 4 x),
    mixed x 1 2,mixed x 1 3,first x 1]

def shift (d p q : ℤ) (x : Vec) : Vec := fun j =>
  d^2*x j - d*q*push 0 x j - d*p*push 5 x j + p*q*push 0 (push 5 x) j

def normal (x : Vec) := shift (x 13) (x 7) (x 9) x

def compact (x : Vec) : Fin 12 → ℤ :=
  let d := x 13
  let p := x 7
  let q := x 9
  ![d,x 8-p,x 10-q,x 11,x 12-p-q,
    d*x 2-p*q,d*x 3-q*x 8,d*x 4-p*x 10,d*x 5-q*x 8-p*x 10+p*q,
    d*x 6-q*x 11,d*x 1-p*x 11,d^2*x 0-d*q*x 1-d*p*x 6+p*q*x 11]

def predict (c : Fin 12 → ℤ) : Fin 12 → ℤ :=
  let d := c 0
  ![d^2,-d*c 4,d*(c 1+c 2-c 4),d*(c 3+c 4+d-c 2),d*(c 3+c 4+d-c 1),
    -c 5,-c 6,-c 7,c 1*c 2-c 8,c 9-c 5-c 6,c 10-c 5-c 7,-c 11-c 3*c 5]

def expand (c : Fin 12 → ℤ) : Vec :=
  let d := c 0
  ![c 11,d*c 10,d*c 5,d*c 6,d*c 7,d*c 8,d*c 9,0,d^2*c 1,0,d^2*c 2,d^2*c 3,d^2*c 4,d^3]

def scaled (x : Vec) (i : Fin 12) :=
  if i = 11 then x 13 * probes x i else probes x i

end ForestWords.Four
