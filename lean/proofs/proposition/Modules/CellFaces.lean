import SeedPermutations
import Transport

namespace Cell120
open Finset Symmetry

noncomputable def faceFor (R : Finset Point) : Finset Point := by
  classical
  exact vertices.filter (fun x => ∀ r ∈ R, dotLin r x = supportLevel)

theorem mem_faceFor {R : Finset Point} {x : Point} :
    x ∈ faceFor R ↔ x ∈ vertices ∧ ∀ r ∈ R, dotLin r x = supportLevel := by
  classical
  unfold faceFor
  exact mem_filter

theorem faceFor_subset {R T : Finset Point} (h : R ⊆ T) :
    faceFor T ⊆ faceFor R := fun _ hx =>
  mem_faceFor.mpr ⟨(mem_faceFor.mp hx).1, fun r hr => (mem_faceFor.mp hx).2 r (h hr)⟩

theorem image_faceFor (g : Symmetry) (R : Finset Point) :
    image g.linear (faceFor R) = faceFor (image g.linear R) := by
  ext y
  obtain ⟨x, rfl⟩ := g.linear.surjective y
  rw [mem_image, mem_faceFor, mem_faceFor, g.vertex_iff]
  exact and_congr_right fun _ => by
    constructor
    · intro h r hr
      obtain ⟨u, rfl⟩ := g.linear.surjective r
      rw [g.orthogonal]
      exact h u (mem_image.mp hr)
    · intro h r hr
      rw [← g.orthogonal]
      exact h _ (mem_image.mpr hr)

noncomputable def negNormal (g : Symmetry) (i : Fin 4) := g.linear.symm (aRoot i)

theorem negNormal_inj (g : Symmetry) : Function.Injective (negNormal g) :=
  g.linear.symm.injective.comp aRoot_inj

theorem negNormal_mem (g : Symmetry) (i : Fin 4) : negNormal g i ∈ roots :=
  (g.symm.root_iff _).mpr (aroot_mem i)

theorem corner_faceFor {v : Point} (g : Symmetry) (hv : g.linear v = Vect.seed.real)
    (I : Finset (Fin 4)) :
    (cornerAt g hv).face I = faceFor (I.map ⟨negNormal g, negNormal_inj g⟩) := by
  ext x
  rw [Corner.mem_face, mem_faceFor]
  have he (i) : (cornerAt g hv).coords v i = supportLevel := by
    change dotLin (aRoot i) (g.linear v) = _
    rw [hv, dot_seed]
  simp only [he, cornerAt_coord, mem_map, Function.Embedding.coeFn_mk]
  exact and_congr_right fun _ =>
    ⟨fun h r ⟨i, hi, hr⟩ => hr ▸ h i hi, fun h i hi => h _ ⟨i, hi, rfl⟩⟩

theorem roots_cover {R : Finset Point} (hR : R ⊆ roots) {v : Point}
    (hv : v ∈ faceFor R) (g : Symmetry) (hg : g.linear v = Vect.seed.real) :
    ∃ I : Finset (Fin 4), I.map ⟨negNormal g, negNormal_inj g⟩ = R := by
  classical
  let I := univ.filter fun i => negNormal g i ∈ R
  refine ⟨I, ?_⟩
  ext r
  rw [mem_map]
  change (∃ i ∈ I, negNormal g i = r) ↔ _
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact (mem_filter.mp hi).2
  · intro hr
    have hr' : g.linear r ∈ roots := (g.root_iff r).mpr (hR hr)
    have hd : dotLin (g.linear r) Vect.seed.real = supportLevel := by
      rw [← hg, g.orthogonal]
      exact (mem_faceFor.mp hv).2 r hr
    obtain ⟨i, hi⟩ := root_active_at_seed hr' hd
    have hri : negNormal g i = r := by
      unfold negNormal
      rw [← hi, LinearEquiv.symm_apply_apply]
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hri.symm ▸ hr⟩, hri⟩

theorem support_faceFor {R : Finset Point} (hR : R ⊆ roots) (hn : (faceFor R).Nonempty) :
    supporting778 vertices (faceFor R) ∧ dim778 (faceFor R) = 4 - R.card := by
  obtain ⟨v, hv⟩ := hn
  obtain ⟨g, hg⟩ := vertex_to_seed (mem_faceFor.mp hv).1
  obtain ⟨I, rfl⟩ := roots_cover hR hv g hg
  rw [← corner_faceFor g hg, (cornerAt g hg).dim_face, card_map]
  exact ⟨(cornerAt g hg).supporting_face _, rfl⟩

theorem faceFor_inj_on {R T : Finset Point} (hR : R ⊆ roots) (hT : T ⊆ roots)
    (hn : (faceFor R).Nonempty) (h : faceFor R = faceFor T) : R = T := by
  obtain ⟨v, hv⟩ := hn
  obtain ⟨g, hg⟩ := vertex_to_seed (mem_faceFor.mp hv).1
  obtain ⟨I, rfl⟩ := roots_cover hR hv g hg
  obtain ⟨J, rfl⟩ := roots_cover hT (h ▸ hv) g hg
  rw [← corner_faceFor g hg, ← corner_faceFor g hg] at h
  have hs₁ := (cornerAt g hg).face_subset_face.mp h.subset
  have hs₂ := (cornerAt g hg).face_subset_face.mp h.symm.subset
  rw [Subset.antisymm hs₂ hs₁]

theorem exists_normals_of_face {T : Finset Point} {k : ℕ} (hT : T ∈ faces778 vertices k) :
    ∃ R : Finset Point, R ⊆ roots ∧ R.card ≤ 4 ∧ k = 4 - R.card ∧ T = faceFor R := by
  obtain ⟨hsub, hs, hd⟩ := mem_faces.mp hT
  obtain ⟨v, hv⟩ := hs.1
  obtain ⟨g, hg⟩ := vertex_to_seed (hsub hv)
  obtain ⟨I, hI⟩ := (cornerAt g hg).eq_face_of_supporting hsub hv hs
  refine ⟨I.map ⟨negNormal g, negNormal_inj g⟩, ?_, ?_, ?_, hI.trans (corner_faceFor g hg I)⟩
  · intro r hr
    obtain ⟨i, _, rfl⟩ := mem_map.mp hr
    exact negNormal_mem g i
  · rw [card_map]
    simpa using card_le_univ I
  · rw [card_map, ← hd, hI, (cornerAt g hg).dim_face]

end Cell120
