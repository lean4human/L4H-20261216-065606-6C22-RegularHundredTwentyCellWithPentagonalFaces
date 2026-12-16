import FaceBasics

namespace Cell120
abbrev Point := Pt778 4

theorem dot_comm (x y : Point) : dotLin x y = dotLin y x := by
  simp only [dotLin_apply, mul_comm (x _)]

theorem dot_sub_left (x y z : Point) : dotLin (x - y) z = dotLin x z - dotLin y z := by
  rw [dot_comm (x - y), map_sub, dot_comm z x, dot_comm z y]

theorem dot_smul_left (t : ℝ) (x y : Point) : dotLin (t • x) y = t * dotLin x y := by
  rw [dot_comm (t • x), map_smul, dot_comm y x]
  rfl

noncomputable def reflectMap (n : Point) : Point →ₗ[ℝ] Point :=
  LinearMap.id - ((1 / 2 : ℝ) • dotLin n).smulRight n

@[simp] theorem reflectMap_apply (n x : Point) :
    reflectMap n x = x - (dotLin n x / 2) • n := by
  change x - ((1 / 2 : ℝ) * dotLin n x) • n = _
  rw [one_div, div_eq_mul_inv, mul_comm]

theorem dot_reflectMap (n x : Point) (hn : dotLin n n = 4) :
    dotLin n (reflectMap n x) = -dotLin n x := by
  rw [reflectMap_apply, map_sub, map_smul, smul_eq_mul, hn]
  ring

theorem reflectMap_invol (n : Point) (hn : dotLin n n = 4) :
    Function.Involutive (reflectMap n) := by
  intro x
  rw [reflectMap_apply n (reflectMap n x), dot_reflectMap n x hn, reflectMap_apply]
  module

noncomputable def reflection (n : Point) (hn : dotLin n n = 4) : Point ≃ₗ[ℝ] Point :=
  LinearEquiv.ofInvolutive (reflectMap n) (reflectMap_invol n hn)

theorem reflection_apply (n : Point) (hn : dotLin n n = 4) (x : Point) :
    reflection n hn x = x - (dotLin n x / 2) • n :=
  reflectMap_apply n x

theorem reflection_orthogonal (n : Point) (hn : dotLin n n = 4) (x y : Point) :
    dotLin (reflection n hn x) (reflection n hn y) = dotLin x y := by
  rw [reflection_apply n hn x, reflection_apply n hn y]
  simp only [dot_sub_left, dot_smul_left, map_sub, map_smul, smul_eq_mul, hn, dot_comm x n]
  ring

theorem orthogonal_sqdist (g : Point ≃ₗ[ℝ] Point)
    (hg : ∀ x y, dotLin (g x) (g y) = dotLin x y) (x y : Point) :
    (∑ i, (g x i - g y i)^2) = ∑ i, (x i - y i)^2 := by
  have h := hg (x - y) (x - y)
  rw [map_sub] at h
  change (∑ i, ((g x - g y) i) * ((g x - g y) i)) =
    (∑ i, ((x - y) i) * ((x - y) i)) at h
  simpa only [Pi.sub_apply, pow_two] using h

end Cell120
