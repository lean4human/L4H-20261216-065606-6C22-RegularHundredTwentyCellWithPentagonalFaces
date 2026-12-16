import Target
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith

namespace Cell120

theorem mem_faces {d k : ℕ} {S T : Finset (Pt778 d)} :
    T ∈ faces778 S k ↔ T ⊆ S ∧ supporting778 S T ∧ dim778 T = k := by
  classical
  simp [faces778]

theorem face_of_face {d : ℕ} {S T U : Finset (Pt778 d)}
    (hUT : U ⊆ T) (hT : supporting778 S T) (hU : supporting778 T U) :
    supporting778 S U := by
  classical
  obtain ⟨_, L, a, hL, hLT⟩ := hT
  obtain ⟨hn, K, b, hK, hKU⟩ := hU
  let deviation := (S.filter (· ∉ T)).image fun x => (K x - b) / (a - L x)
  let c := ((insert 0 deviation).max' (Finset.mem_insert_self 0 deviation |> fun h => ⟨0,h⟩)) + 1
  refine ⟨hn, c • L + K, c * a + b, ?_, ?_⟩
  · intro x hx
    change c * L x + K x ≤ c * a + b
    by_cases ht : x ∈ T
    · rw [(hLT x hx).mp ht]
      linarith only [hK x ht]
    · have hv : L x < a :=
        lt_of_le_of_ne (hL x hx) (fun h => ht ((hLT x hx).mpr h))
      have hmem : (K x - b) / (a - L x) ∈ insert 0 deviation := by
        apply Finset.mem_insert_of_mem
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, ht⟩, rfl⟩
      have hc : (K x - b) / (a - L x) < c :=
        lt_of_le_of_lt (Finset.le_max' _ _ hmem) (lt_add_one _)
      have hlt := (div_lt_iff₀ (by linarith only [hv] : 0 < a - L x)).mp hc
      linarith only [hlt]
  · intro x hx
    change x ∈ U ↔ c * L x + K x = c * a + b
    by_cases ht : x ∈ T
    · rw [(hLT x hx).mp ht, hKU x ht, add_right_inj]
    · have hv : L x < a :=
        lt_of_le_of_ne (hL x hx) (fun h => ht ((hLT x hx).mpr h))
      have hmem : (K x - b) / (a - L x) ∈ insert 0 deviation := by
        apply Finset.mem_insert_of_mem
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, ht⟩, rfl⟩
      have hc : (K x - b) / (a - L x) < c :=
        lt_of_le_of_lt (Finset.le_max' _ _ hmem) (lt_add_one _)
      have hlt := (div_lt_iff₀ (by linarith only [hv] : 0 < a - L x)).mp hc
      exact iff_of_false (fun hu => ht (hUT hu)) (by linarith only [hlt])

theorem restrict_support {d : ℕ} {S T U : Finset (Pt778 d)} (hTS : T ⊆ S)
    (hU : supporting778 S U) : supporting778 T U := by
  obtain ⟨hn, L, a, hle, heq⟩ := hU
  exact ⟨hn, L, a, fun x hx => hle x (hTS hx), fun x hx => heq x (hTS hx)⟩

theorem dim_singleton {d : ℕ} (x : Pt778 d) : dim778 ({x} : Finset _) = 0 := by
  simp [dim778]

theorem eq_singleton_of_dim_zero {d : ℕ} {T : Finset (Pt778 d)}
    (h : dim778 T = 0) {x : Pt778 d} (hx : x ∈ T) : T = {x} := by
  have hbot := Submodule.finrank_eq_zero.mp h
  have hsub := (vectorSpan_eq_bot_iff_subsingleton ℝ).mp hbot
  ext y
  simp only [Finset.mem_singleton]
  exact ⟨fun hy => hsub hy hx, fun hy => hy.symm ▸ hx⟩

def dotLin {d : ℕ} (u : Pt778 d) : Pt778 d →ₗ[ℝ] ℝ where
  toFun x := ∑ i, u i * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c y := by simp [Finset.mul_sum, mul_left_comm]

@[simp] theorem dotLin_apply {d : ℕ} (u x : Pt778 d) :
    dotLin u x = ∑ i, u i * x i := rfl

theorem all_singletons_supporting_of_sphere {d : ℕ} {S : Finset (Pt778 d)}
    {r : ℝ} (hr : ∀ x ∈ S, dotLin x x = r) {v : Pt778 d} (hv : v ∈ S) :
    supporting778 S {v} := by
  classical
  have hsq (x) (hx : x ∈ S) :
      (∑ i, (v i - x i) ^ 2) = 2 * (r - dotLin v x) := by
    have hv' := hr v hv
    have hx' := hr x hx
    simp only [dotLin_apply] at hv' hx' ⊢
    calc
      _ = ∑ i, (v i * v i + x i * x i - 2 * (v i * x i)) :=
        Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hv', hx']
        ring
  refine ⟨Finset.singleton_nonempty _, dotLin v, r, ?_, ?_⟩
  · intro x hx
    have hn : 0 ≤ ∑ i, (v i - x i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith only [hsq x hx, hn]
  · intro x hx
    simp only [Finset.mem_singleton]
    constructor
    · intro h
      rw [h]
      exact hr v hv
    · intro he
      have hz : (∑ i, (v i - x i) ^ 2) = 0 := by rw [hsq x hx, he]; ring
      have hall := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => sq_nonneg (v i - x i))).mp hz
      funext i
      have h := hall i (Finset.mem_univ i)
      nlinarith only [h]

theorem f_zero_eq_card {d : ℕ} {S : Finset (Pt778 d)}
    {r : ℝ} (hr : ∀ x ∈ S, dotLin x x = r) : f778 S 0 = S.card := by
  classical
  unfold f778
  rw [show faces778 S 0 = S.image (fun x => ({x} : Finset (Pt778 d))) by
    ext T
    constructor
    · intro hT
      obtain ⟨hs, hp, hd⟩ := mem_faces.mp hT
      obtain ⟨x, hx⟩ := hp.1
      have he := eq_singleton_of_dim_zero hd hx
      exact Finset.mem_image.mpr ⟨x, hs hx, he.symm⟩
    · intro hT
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hT
      exact mem_faces.mpr ⟨Finset.singleton_subset_iff.mpr hx,
        all_singletons_supporting_of_sphere hr hx, dim_singleton x⟩]
  exact Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h)

end Cell120
