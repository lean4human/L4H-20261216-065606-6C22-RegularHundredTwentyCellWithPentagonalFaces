import Golden
import Mathlib.Data.Fin.VecNotation

namespace Cell120

abbrev Vect := Golden × Golden × Golden × Golden

namespace Vect

def coord (x : Vect) : Fin 4 → Golden := ![x.1, x.2.1, x.2.2.1, x.2.2.2]
def ofFun (f : Fin 4 → Golden) : Vect := (f 0, f 1, f 2, f 3)

@[simp] theorem coord_ofFun (f : Fin 4 → Golden) (i : Fin 4) : (ofFun f).coord i = f i := by
  fin_cases i <;> rfl

@[simp] theorem ofFun_coord (x : Vect) : ofFun x.coord = x := by
  rcases x with ⟨a,b,c,d⟩
  rfl

noncomputable def real (x : Vect) (i : Fin 4) : ℝ := (x.coord i).eval

theorem real_injective : Function.Injective real := by
  intro x y h
  have eq : x.coord = y.coord := funext fun i => Golden.eval_injective (congrFun h i)
  rw [← ofFun_coord x, ← ofFun_coord y, eq]

def dot (x y : Vect) : Golden :=
  Golden.add (Golden.add ((x.coord 0).mul (y.coord 0)) ((x.coord 1).mul (y.coord 1)))
    (Golden.add ((x.coord 2).mul (y.coord 2)) ((x.coord 3).mul (y.coord 3)))

theorem eval_dot (x y : Vect) :
    (dot x y).eval = ∑ i : Fin 4, real x i * real y i := by
  rw [Fin.sum_univ_four]
  simp only [dot, real, Golden.eval_add, Golden.eval_mul]
  ring

def reflect (n x : Vect) : Vect :=
  ofFun fun i => (x.coord i).sub ((dot n x).half.mul (n.coord i))

theorem reflect_real {n x : Vect} (h : (dot n x).isEven = true) (i : Fin 4) :
    (reflect n x).real i = x.real i - (∑ j : Fin 4, n.real j * x.real j) / 2 * n.real i := by
  simp [reflect, real, Golden.eval_half h, eval_dot]

def swapNormal : Vect := ((1,0),(-1,0),(-1,0),(-1,0))
def seed : Vect := ((2,0),(2,0),(0,0),(0,0))

def bound : Golden := (2,2)

def activeRoots : Fin 4 → Vect :=
  ![((0,1),(1,0),(-1,1),(0,0)), ((0,1),(1,0),(1,-1),(0,0)),
    ((1,0),(0,1),(0,0),(-1,1)), ((1,0),(0,1),(0,0),(1,-1))]

def neighbors : Fin 4 → Vect :=
  ![((0,1),(-1,2),(1,-1),(0,0)), ((0,1),(-1,2),(-1,1),(0,0)),
    ((-1,2),(0,1),(0,0),(1,-1)), ((-1,2),(0,1),(0,0),(-1,1))]



end Vect
end Cell120
