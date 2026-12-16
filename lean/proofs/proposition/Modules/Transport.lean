import FaceBasics

namespace Cell120
open Finset

noncomputable def image (g : Pt778 4 ≃ₗ[ℝ] Pt778 4) (S : Finset (Pt778 4)) :
    Finset (Pt778 4) := S.map g.toEquiv.toEmbedding

theorem mem_image {g : Pt778 4 ≃ₗ[ℝ] Pt778 4} {S : Finset (Pt778 4)} {x : Pt778 4} :
    g x ∈ image g S ↔ x ∈ S := by
  simp [image]

theorem image_symm_image (g : Pt778 4 ≃ₗ[ℝ] Pt778 4) (S : Finset (Pt778 4)) :
    image g.symm (image g S) = S := by
  ext x
  have h := (mem_image (g := g.symm) (S := image g S) (x := g x)).trans (mem_image (g := g))
  simpa only [LinearEquiv.symm_apply_apply] using h

theorem image_subset {g : Pt778 4 ≃ₗ[ℝ] Pt778 4} {S T : Finset (Pt778 4)} (h : S ⊆ T) :
    image g S ⊆ image g T := by
  intro y hy
  obtain ⟨x, rfl⟩ := g.surjective y
  exact mem_image.mpr (h (mem_image.mp hy))

theorem image_dim (g : Pt778 4 ≃ₗ[ℝ] Pt778 4) (S : Finset (Pt778 4)) :
    dim778 (image g S) = dim778 S := by
  have hh : (↑(image g S) : Set (Pt778 4)) = g.toLinearMap '' (↑S : Set _) := by
    ext y
    simp [image]
  have hs := g.toLinearMap.toAffineMap.map_vectorSpan (s := (↑S : Set (Pt778 4)))
  simp only [LinearMap.toAffineMap_linear, LinearMap.coe_toAffineMap] at hs
  unfold dim778
  rw [hh, ← hs]
  exact LinearEquiv.finrank_map_eq g _

theorem image_supporting {g : Pt778 4 ≃ₗ[ℝ] Pt778 4} {S T : Finset (Pt778 4)}
    (h : supporting778 S T) : supporting778 (image g S) (image g T) := by
  obtain ⟨⟨z,hz⟩, L, a, hle, heq⟩ := h
  refine ⟨⟨g z, mem_image.mpr hz⟩, L.comp g.symm.toLinearMap, a, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := g.surjective y
    simpa using hle x (mem_image.mp hy)
  · intro y hy
    obtain ⟨x, rfl⟩ := g.surjective y
    simpa [mem_image] using heq x (mem_image.mp hy)

theorem image_face {g : Pt778 4 ≃ₗ[ℝ] Pt778 4} {S T : Finset (Pt778 4)}
    {k : ℕ} (h : T ∈ faces778 S k) : image g T ∈ faces778 (image g S) k := by
  obtain ⟨hs,hp,hd⟩ := mem_faces.mp h
  exact mem_faces.mpr ⟨image_subset hs, image_supporting hp, (image_dim g T).trans hd⟩

theorem image_f (g : Pt778 4 ≃ₗ[ℝ] Pt778 4) (S : Finset (Pt778 4)) (k : ℕ) :
    f778 (image g S) k = f778 S k := by
  classical
  unfold f778
  rw [show faces778 (image g S) k = (faces778 S k).image (image g) by
    ext T
    constructor
    · intro h
      have h' := image_face (g := g.symm) h
      rw [image_symm_image] at h'
      refine Finset.mem_image.mpr ⟨image g.symm T,h', ?_⟩
      simpa using image_symm_image g.symm T
    · intro h
      obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp h
      exact image_face hU]
  apply Finset.card_image_of_injective
  intro U T h
  have h' := congrArg (image g.symm) h
  rwa [image_symm_image, image_symm_image] at h'

end Cell120
