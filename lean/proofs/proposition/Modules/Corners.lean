import FaceBasics

namespace Cell120
open Finset

/-- The supporting coordinates at a simple vertex and a witness on each edge. -/
structure Corner (S : Finset (Pt778 4)) (v : Pt778 4) where
  coords : Pt778 4 ≃ₗ[ℝ] Pt778 4
  delta : ℝ
  delta_pos : 0 < delta
  vertex_mem : v ∈ S
  bounds : ∀ x ∈ S, ∀ i, coords x i ≤ coords v i
  neighbor_mem : ∀ i : Fin 4, v - delta • coords.symm (Pi.single i 1) ∈ S

namespace Corner

variable {S : Finset (Pt778 4)} {v : Pt778 4} (c : Corner S v)
noncomputable def basis : Module.Basis (Fin 4) ℝ (Pt778 4) := .ofEquivFun c.coords

@[simp] theorem basis_apply (i : Fin 4) : c.basis i = c.coords.symm (Pi.single i 1) := by
  simp [basis]

noncomputable def neighbor (i : Fin 4) : Pt778 4 := v - c.delta • c.basis i

theorem mem_neighbor (i : Fin 4) : c.neighbor i ∈ S := by
  simpa [neighbor] using c.neighbor_mem i

theorem coords_neighbor (i j : Fin 4) :
    c.coords (c.neighbor i) j = c.coords v j - if j = i then c.delta else 0 := by
  simp only [neighbor, basis_apply, map_sub, map_smul, LinearEquiv.apply_symm_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs <;> simp_all

noncomputable def face (I : Finset (Fin 4)) : Finset (Pt778 4) := by
  classical
  exact S.filter fun x => ∀ i ∈ I, c.coords x i = c.coords v i

theorem mem_face {I : Finset (Fin 4)} {x : Pt778 4} :
    x ∈ c.face I ↔ x ∈ S ∧ ∀ i ∈ I, c.coords x i = c.coords v i := by
  classical
  simp [face]

theorem vertex_mem_face (I : Finset (Fin 4)) : v ∈ c.face I :=
  c.mem_face.mpr ⟨c.vertex_mem, fun _ _ => rfl⟩

theorem neighbor_mem_face {I : Finset (Fin 4)} (i : Fin 4) :
    c.neighbor i ∈ c.face I ↔ i ∉ I := by
  constructor
  · intro hn hi
    have h := (c.mem_face.mp hn).2 i hi
    simp only [c.coords_neighbor, sub_eq_self] at h
    exact c.delta_pos.ne' h
  · intro hi
    exact c.mem_face.mpr ⟨c.mem_neighbor i, fun j hj => by
      rw [c.coords_neighbor, ite_eq_right (show j ≠ i from fun h => hi (h ▸ hj)), sub_zero]⟩

theorem face_subset_face {I J : Finset (Fin 4)} : c.face I ⊆ c.face J ↔ J ⊆ I := by
  classical
  constructor
  · intro h i hi
    by_contra hn
    exact ((c.neighbor_mem_face i).mp (h ((c.neighbor_mem_face i).mpr hn))) hi
  · intro h x hx
    obtain ⟨hs, he⟩ := c.mem_face.mp hx
    exact c.mem_face.mpr ⟨hs, fun i hi => he i (h hi)⟩

theorem coordinates_expansion (x : Pt778 4) :
    (∑ i : Fin 4, c.coords x i • c.basis i) = x := by
  simpa only [basis, Module.Basis.ofEquivFun_repr_apply] using c.basis.sum_repr x

theorem supporting_face (I : Finset (Fin 4)) : supporting778 S (c.face I) := by
  classical
  let L : Pt778 4 →ₗ[ℝ] ℝ :=
    ∑ i ∈ I, (LinearMap.proj i : Pt778 4 →ₗ[ℝ] ℝ).comp c.coords.toLinearMap
  have he (x : Pt778 4) : L x = ∑ i ∈ I, c.coords x i := by
    simp [L, LinearMap.sum_apply]
  refine ⟨⟨v, c.vertex_mem_face I⟩, L, L v, ?_, ?_⟩
  · intro x hx
    simpa only [he] using sum_le_sum (fun i _ => c.bounds x hx i)
  · intro x hx
    rw [c.mem_face, and_iff_right hx, he, he]
    exact (sum_eq_sum_iff_of_le (fun i _ => c.bounds x hx i)).symm

theorem eq_face_of_supporting {T : Finset (Pt778 4)} (hTS : T ⊆ S) (hv : v ∈ T)
    (hT : supporting778 S T) : ∃ I, T = c.face I := by
  classical
  obtain ⟨_, L, a, hle, heq⟩ := hT
  have hLv := (heq v (hTS hv)).mp hv
  have hcoef (i : Fin 4) : 0 ≤ L (c.basis i) := by
    have hi := hle (c.neighbor i) (c.mem_neighbor i)
    simp only [neighbor, map_sub, map_smul, smul_eq_mul, hLv, sub_le_self_iff] at hi
    exact nonneg_of_mul_nonneg_right hi c.delta_pos
  let I := univ.filter fun i => 0 < L (c.basis i)
  refine ⟨I, ?_⟩
  ext x
  by_cases hx : x ∈ S
  · rw [c.mem_face, and_iff_right hx, heq x hx, ← hLv, ← sub_eq_zero, ← map_sub,
      ← c.coordinates_expansion (x - v), map_sum]
    have h (i : Fin 4) : c.coords (x - v) i * L (c.basis i) ≤ 0 := by
      simp only [map_sub, Pi.sub_apply]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (c.bounds x hx i)) (hcoef i)
    simp_rw [map_smul, smul_eq_mul]
    rw [sum_eq_zero_iff_of_nonpos (fun i _ => h i)]
    simp only [Finset.mem_univ, true_implies, I, mem_filter, true_and, map_sub, Pi.sub_apply,
      mul_eq_zero, sub_eq_zero]
    exact ⟨fun hh i hi => (hh i).resolve_right hi.ne',
      fun hh i => (eq_or_lt_of_le (hcoef i)).elim (fun hz => Or.inr hz.symm)
        (fun hp => Or.inl (hh i hp))⟩
  · exact iff_of_false (fun ht => hx (hTS ht)) (fun hf => hx (c.mem_face.mp hf).1)

theorem dim_face (I : Finset (Fin 4)) : dim778 (c.face I) = 4 - I.card := by
  classical
  let J : Finset (Fin 4) := univ \ I
  let b : J → Pt778 4 := fun i => c.basis i.1
  have hJ : J.card = 4 - I.card := by simp [J, card_sdiff_of_subset (subset_univ I)]
  suffices hs : vectorSpan ℝ (↑(c.face I) : Set (Pt778 4)) =
      Submodule.span ℝ (Set.range b) by
    unfold dim778
    have hb : LinearIndependent ℝ b :=
      c.basis.linearIndependent.comp _ Subtype.val_injective
    rw [hs, finrank_span_eq_card hb]
    simpa using hJ
  rw [vectorSpan_eq_span_vsub_set_right ℝ (c.vertex_mem_face I)]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    change x - v ∈ Submodule.span ℝ (Set.range b)
    have he := (c.mem_face.mp hx).2
    rw [← c.coordinates_expansion (x - v)]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i ∈ I
    · simp [he i hi]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, by simp [J, hi]⟩, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    have hi' : i ∉ I := (mem_sdiff.mp hi).2
    have hmem : c.neighbor i - v ∈
        Submodule.span ℝ ((fun p : Pt778 4 => p -ᵥ v) '' ↑(c.face I)) :=
      Submodule.subset_span ⟨c.neighbor i, (c.neighbor_mem_face i).mpr hi', rfl⟩
    have hscale := Submodule.smul_mem _ (-c.delta)⁻¹ hmem
    have hn : c.neighbor i - v = (-c.delta) • c.basis i := by unfold neighbor; module
    change c.basis i ∈ Submodule.span ℝ ((fun x : Pt778 4 => x -ᵥ v) '' ↑(c.face I))
    have hs : (-c.delta)⁻¹ • (c.neighbor i - v) = c.basis i := by
      rw [hn, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr c.delta_pos.ne'), one_smul]
    rwa [hs] at hscale

end Corner
end Cell120
