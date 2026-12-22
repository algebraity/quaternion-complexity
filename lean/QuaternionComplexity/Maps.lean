import QuaternionComplexity.Model

/-! The maps are stated on coordinate vectors in the order 1, i, j, k.
For the commutator only the three imaginary outputs are requested. -/
namespace QuaternionComplexity
variable {n : ℕ} {F : Type*} [CommRing F]

def pairing (x y : Vec n F) : F := ∑ i, x i * y i

def dot (x y : Vec n F) : Vec 1 F := fun _ => pairing x y

def hamilton (x y : Vec 4 F) : Vec 4 F :=
  ![x 0*y 0 - x 1*y 1 - x 2*y 2 - x 3*y 3,
    x 0*y 1 + x 1*y 0 + x 2*y 3 - x 3*y 2,
    x 0*y 2 - x 1*y 3 + x 2*y 0 + x 3*y 1,
    x 0*y 3 + x 1*y 2 - x 2*y 1 + x 3*y 0]

def cross (x y : Vec 3 F) : Vec 3 F :=
  ![x 1*y 2 - x 2*y 1, x 2*y 0 - x 0*y 2, x 0*y 1 - x 1*y 0]

def im (x : Vec 4 F) : Vec 3 F := fun i => x i.succ
def pureQ (x : Vec 3 F) : Vec 4 F := ![0, x 0, x 1, x 2]

def commutator (x y : Vec 4 F) : Vec 3 F := im (hamilton x y - hamilton y x)
def imagProduct (x y : Vec 3 F) : Vec 4 F := hamilton (pureQ x) (pureQ y)

theorem commutator_eq (x y : Vec 4 F) :
    hamilton x y - hamilton y x = pureQ ((2 : F) • cross (im x) (im y)) := by
  funext k
  fin_cases k <;> norm_num [pureQ,hamilton,cross,im] <;> ring

def add (x : Vec 8 F) : Vec 4 F := fun i => x (i.castAdd 4) + x (i.natAdd 4)
def conjQ (x : Vec 4 F) : Vec 4 F := ![x 0, -x 1, -x 2, -x 3]
def normSq (x : Vec 4 F) : Vec 1 F := dot x x
def square (x : Vec 4 F) : Vec 4 F := hamilton x x

/-- The homogeneous rotation matrix, in row-major order. -/
def rotation (x : Vec 4 F) : Vec 9 F :=
  let w := x 0
  let a := x 1
  let b := x 2
  let c := x 3
  ![w^2+a^2-b^2-c^2, 2*(a*b-w*c), 2*(a*c+w*b),
    2*(a*b+w*c), w^2-a^2+b^2-c^2, 2*(b*c-w*a),
    2*(a*c-w*b), 2*(b*c+w*a), w^2-a^2-b^2+c^2]

def withOne (x : Vec 4 F) : Vec 5 F := ![x 0, x 1, x 2, x 3, 1]

end QuaternionComplexity
