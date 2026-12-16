import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Cell120

/-- An integer combination of 1 and the golden ratio. -/
abbrev Golden := ℤ × ℤ

namespace Golden

noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

theorem phi_sq : phi ^ 2 = phi + 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  unfold phi
  nlinarith

noncomputable def eval (x : Golden) : ℝ := x.1 + x.2 * phi

def add (x y : Golden) : Golden := (x.1 + y.1, x.2 + y.2)
def neg (x : Golden) : Golden := (-x.1, -x.2)
def sub (x y : Golden) : Golden := add x (neg y)
def mul (x y : Golden) : Golden :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

def half (x : Golden) : Golden := (x.1 / 2, x.2 / 2)
def isEven (x : Golden) : Bool := x.1 % 2 == 0 && x.2 % 2 == 0

@[simp] theorem eval_add (x y : Golden) : eval (add x y) = eval x + eval y := by
  simp [eval, add]
  ring

@[simp] theorem eval_neg (x : Golden) : eval (neg x) = -eval x := by
  simp [eval, neg]
  ring

@[simp] theorem eval_sub (x y : Golden) : eval (sub x y) = eval x - eval y := by
  simp [sub, sub_eq_add_neg]

@[simp] theorem eval_mul (x y : Golden) : eval (mul x y) = eval x * eval y := by
  simp only [eval, mul, Int.cast_add, Int.cast_mul]
  linear_combination -(x.2 : ℝ) * (y.2 : ℝ) * phi_sq

theorem eval_half {x : Golden} (hx : isEven x = true) :
    eval (half x) = eval x / 2 := by
  simp only [isEven, Bool.and_eq_true, beq_iff_eq] at hx
  have ha : (x.1 / 2 : ℤ) * 2 = x.1 := by omega
  have hb : (x.2 / 2 : ℤ) * 2 = x.2 := by omega
  have ha' : ((x.1 / 2 : ℤ) : ℝ) * 2 = x.1 := by exact_mod_cast ha
  have hb' : ((x.2 / 2 : ℤ) : ℝ) * 2 = x.2 := by exact_mod_cast hb
  unfold eval half
  dsimp
  linear_combination (ha' + phi * hb') / 2

theorem irrational_phi : Irrational phi := by
  have h : Irrational (Real.sqrt 5) := by
    have hp : Nat.Prime 5 := by decide
    simpa using hp.irrational_sqrt
  have h' := (h.ratCast_add (1 : ℚ)).div_ratCast (q := (2 : ℚ)) (by decide)
  simpa [phi] using h'

theorem eval_injective : Function.Injective eval := by
  intro x y h
  have hsub : eval (sub x y) = 0 := by simp [h]
  rcases hz : sub x y with ⟨a, b⟩
  rw [hz] at hsub
  change (a : ℝ) + (b : ℝ) * phi = 0 at hsub
  have hb : b = 0 := by
    by_contra hb
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    have hn : phi ≠ (-a : ℤ) / (b : ℤ) :=
      (irrational_iff_ne_rational phi).mp irrational_phi (-a) b hb
    apply hn
    push_cast
    exact (eq_div_iff hb').mpr (by linarith only [hsub])
  have ha : a = 0 := by
    simpa [hb] using hsub
  have hzero : sub x y = (0, 0) := hz.trans (by simp [ha, hb])
  rcases x with ⟨a₁, b₁⟩
  rcases y with ⟨a₂, b₂⟩
  simp only [sub, add, neg, Prod.mk.injEq] at hzero ⊢
  exact ⟨by omega, by omega⟩

/-- Decide nonnegativity by comparing the squares of the two terms of
    `2 * eval x = (2 * x.1 + x.2) + x.2 * √5` when their signs differ. -/
def nonneg (x : Golden) : Bool :=
  let a := 2 * x.1 + x.2
  let b := x.2
  if b ≥ 0 then
    if a ≥ 0 then true else decide (a ^ 2 ≤ 5 * b ^ 2)
  else
    if a < 0 then false else decide (5 * b ^ 2 ≤ a ^ 2)

theorem nonneg_iff (x : Golden) : nonneg x = true ↔ 0 ≤ eval x := by
  let a : ℤ := 2 * x.1 + x.2
  let b : ℤ := x.2
  let r : ℝ := Real.sqrt 5
  have hr : 0 < r := by dsimp [r]; positivity
  have hrs : r ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have he : 2 * eval x = (a : ℝ) + (b : ℝ) * r := by
    simp only [eval, phi, a, b, r, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    ring
  change (if b ≥ 0 then
      if a ≥ 0 then true else decide (a ^ 2 ≤ 5 * b ^ 2)
    else if a < 0 then false else decide (5 * b ^ 2 ≤ a ^ 2)) = true ↔ _
  rw [← mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 2 by norm_num), he]
  split_ifs with hb ha ha
  · have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
    have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
    simp [add_nonneg ha' (mul_nonneg hb' hr.le)]
  · have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
    have ha' : (a : ℝ) < 0 := by exact_mod_cast lt_of_not_ge ha
    rw [decide_eq_true_eq]
    have heq : ((b : ℝ) * r) ^ 2 = 5 * (b : ℝ)^2 := by rw [mul_pow, hrs]; ring
    rw [← neg_le_iff_add_nonneg', ← sq_le_sq₀ (neg_nonneg.mpr ha'.le)
      (mul_nonneg hb' hr.le), neg_sq, heq]
    exact_mod_cast Iff.rfl
  · have hb' : (b : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hb
    have ha' : (a : ℝ) < 0 := by exact_mod_cast ha
    have hneg := add_neg ha' (mul_neg_of_neg_of_pos hb' hr)
    simp [not_le.mpr hneg]
  · have hb' : (b : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hb
    have ha' : (0 : ℝ) ≤ a := by exact_mod_cast le_of_not_gt ha
    rw [decide_eq_true_eq]
    have heq : (-(b : ℝ) * r) ^ 2 = 5 * (b : ℝ)^2 := by
      rw [mul_pow, hrs, neg_sq]; ring
    rw [← neg_le_iff_add_nonneg, ← neg_mul,
      ← sq_le_sq₀ (mul_nonneg (neg_nonneg.mpr hb'.le) hr.le) ha', heq]
    exact_mod_cast Iff.rfl

end Golden
end Cell120
