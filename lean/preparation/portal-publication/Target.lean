import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

abbrev Pt778 (d : ℕ) := Fin d → ℝ

noncomputable def dim778 {d : ℕ} (S : Finset (Pt778 d)) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ (S : Set (Pt778 d)))

def supporting778 {d : ℕ} (S T : Finset (Pt778 d)) : Prop :=
  T.Nonempty ∧ ∃ L : Pt778 d →ₗ[ℝ] ℝ, ∃ a : ℝ,
    (∀ x ∈ S, L x ≤ a) ∧ ∀ x ∈ S, (x ∈ T ↔ L x = a)

noncomputable def faces778 {d : ℕ} (S : Finset (Pt778 d)) (k : ℕ) :
    Finset (Finset (Pt778 d)) := by
  classical
  exact S.powerset.filter fun T => supporting778 S T ∧ dim778 T = k

noncomputable def f778 {d : ℕ} (S : Finset (Pt778 d)) (k : ℕ) : ℕ :=
  (faces778 S k).card

def flag778 (S : Finset (Pt778 4)) (F : Fin 4 → Finset (Pt778 4)) : Prop :=
  (∀ i, F i ∈ faces778 S i.val) ∧ ∀ i j, i ≤ j → F i ⊆ F j

def regular778 (S : Finset (Pt778 4)) : Prop :=
  ∀ F G, flag778 S F → flag778 S G →
    ∃ e : Pt778 4 ≃ Pt778 4, (∀ x, x ∈ S ↔ e x ∈ S) ∧
      (∀ x y, (∑ i, (e x i - e y i)^2) = ∑ i, (x i - y i)^2) ∧
      ∀ i x, x ∈ F i ↔ e x ∈ G i

def wishpool_target_prop : Prop :=
  ∃ S : Finset (Pt778 4), dim778 S = 4 ∧ regular778 S ∧ f778 S 3 = 120 ∧
    (∀ T ∈ faces778 S 2, f778 T 0 = 5) ∧
    (∀ U ∈ faces778 S 3, f778 U 2 = 12)