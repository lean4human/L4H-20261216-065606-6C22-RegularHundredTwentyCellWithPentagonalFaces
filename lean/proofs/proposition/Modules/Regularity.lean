import CellFaces
import Chain

namespace Cell120
open Finset Symmetry

noncomputable def canonicalIndices (k : ℕ) : Finset (Fin 4) :=
  univ.filter (fun i => i.val < 4 - k)

theorem image_vertices (g : Symmetry) : image g.linear vertices = vertices := by
  ext x
  obtain ⟨y, rfl⟩ := g.linear.surjective x
  rw [mem_image, g.vertex_iff]

theorem image_corner_face {v : Point} (g : Symmetry) (hv : g.linear v = Vect.seed.real)
    (I : Finset (Fin 4)) :
    image g.linear ((cornerAt g hv).face I) = seedCorner.face I := by
  ext x
  obtain ⟨y, rfl⟩ := g.linear.surjective x
  rw [mem_image, Corner.mem_face, Corner.mem_face, g.vertex_iff]
  change (y ∈ vertices ∧ ∀ i ∈ I, seedCoords (g.linear y) i = seedCoords (g.linear v) i) ↔ _
  rw [hv]
  rfl

theorem permutes_seed_faces (p : Equiv.Perm (Fin 4)) (g : Symmetry)
    (h : ∀ i, g.linear (aRoot i) = aRoot (p i)) (I J : Finset (Fin 4))
    (hI : ∀ i, i ∈ I ↔ p i ∈ J) :
    image g.linear (seedCorner.face I) = seedCorner.face J := by
  ext x
  obtain ⟨y, rfl⟩ := g.linear.surjective x
  rw [mem_image, Corner.mem_face, Corner.mem_face, g.vertex_iff]
  simp only [seedCorner, seedCoords_apply, dot_seed]
  exact and_congr_right fun _ => by
    constructor
    · intro hs j hj
      obtain ⟨i, rfl⟩ := p.surjective j
      rw [← h, g.orthogonal]
      exact hs i ((hI i).mpr hj)
    · intro hs i hi
      rw [← g.orthogonal (aRoot i) y, h]
      exact hs _ ((hI i).mp hi)

theorem canonical_flag {F : Fin 4 → Finset Point} (hF : flag778 vertices F) :
    ∃ g : Symmetry, ∀ i, image g.linear (F i) = seedCorner.face (canonicalIndices i.val) := by
  classical
  obtain ⟨v, hv⟩ := (mem_faces.mp (hF.1 0)).2.1.1
  have hvF (i : Fin 4) : v ∈ F i := hF.2 0 i (Fin.zero_le i) hv
  obtain ⟨g, hg⟩ := vertex_to_seed ((mem_faces.mp (hF.1 0)).1 hv)
  let c := cornerAt g hg
  have h (i : Fin 4) := mem_faces.mp (hF.1 i)
  choose I hi using fun i => c.eq_face_of_supporting (h i).1 (hvF i) (h i).2.1
  have hc (i : Fin 4) : (I i).card = 4 - i.val := by
    have hdim := c.dim_face (I i)
    rw [← hi i, (h i).2.2] at hdim
    have hI : (I i).card ≤ 4 := by simpa using card_le_univ (I i)
    omega
  have hs (i j) (hij : i ≤ j) : I j ⊆ I i := by
    apply c.face_subset_face.mp
    rw [← hi i, ← hi j]
    exact hF.2 i j hij
  obtain ⟨p, hp⟩ := chain_has_order I hc hs
  obtain ⟨k, _, hk⟩ := realize_perm p
  refine ⟨g.trans k, fun i => ?_⟩
  have h₁ : image g.linear (F i) = seedCorner.face (I i) :=
    (congrArg (image g.linear) (hi i)).trans (image_corner_face g hg _)
  have h₂ := permutes_seed_faces p k hk (I i) (canonicalIndices i.val)
    (fun j => by simpa [canonicalIndices] using hp i j)
  ext x
  obtain ⟨y, rfl⟩ := (g.trans k).linear.surjective x
  rw [mem_image, ← h₂]
  change y ∈ F i ↔ k.linear (g.linear y) ∈ image k.linear (seedCorner.face (I i))
  rw [mem_image, ← h₁, mem_image]

theorem regular_vertices : regular778 vertices := by
  intro F G hF hG
  obtain ⟨g, hg⟩ := canonical_flag hF
  obtain ⟨h, hh⟩ := canonical_flag hG
  let k := g.trans h.symm
  refine ⟨k.linear.toEquiv, fun x => (k.vertex_iff x).symm,
    orthogonal_sqdist k.linear k.orthogonal, fun i x => ?_⟩
  have he : h.linear (k.linear x) = g.linear x := h.linear.apply_symm_apply _
  change x ∈ F i ↔ k.linear x ∈ G i
  rw [← mem_image (g := g.linear), hg, ← hh,
    ← he, mem_image]

theorem face_to_seed_pair {T : Finset Point} (hT : T ∈ faces778 vertices 2) :
    ∃ g : Symmetry, image g.linear T = seedCorner.face {0,1} := by
  classical
  obtain ⟨hs, ht, hd⟩ := mem_faces.mp hT
  obtain ⟨v, hv⟩ := ht.1
  obtain ⟨g, hg⟩ := vertex_to_seed (hs hv)
  let c := cornerAt g hg
  obtain ⟨I, hI⟩ := c.eq_face_of_supporting hs hv ht
  have hd' := c.dim_face I
  rw [← hI, hd] at hd'
  have hc : I.card = 2 := by omega
  obtain ⟨a,b,hab,hab'⟩ := Finset.card_eq_two.mp hc
  let J : Finset (Fin 4) := {0,1}
  let p₁ : Equiv.Perm (Fin 4) := Equiv.swap a 0
  let p₂ : Equiv.Perm (Fin 4) := Equiv.swap (p₁ b) 1
  let p := p₁.trans p₂
  have ha : p₁ a = 0 := Equiv.swap_apply_left _ _
  have hb : p₁ b ≠ 0 := fun hb => hab ((p₁.injective (hb.trans ha.symm)).symm)
  have hpa : p a = 0 := by
    change p₂ (p₁ a) = 0
    rw [ha]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hb) (by decide)
  have hpb : p b = 1 := Equiv.swap_apply_left _ _
  have hIJ (i : Fin 4) : i ∈ I ↔ p i ∈ J := by
    rw [hab']
    simp [J, ← hpa, ← hpb, p.injective.eq_iff]
  obtain ⟨k, _, hk⟩ := realize_perm p
  use g.trans k
  have h₁ : image g.linear T = seedCorner.face I :=
    (congrArg (image g.linear) hI).trans (image_corner_face g hg _)
  have h₂ := permutes_seed_faces p k hk I J hIJ
  ext x
  obtain ⟨y, rfl⟩ := (g.trans k).linear.surjective x
  rw [mem_image, ← h₂]
  change y ∈ T ↔ k.linear (g.linear y) ∈ image k.linear (seedCorner.face I)
  rw [mem_image, ← h₁, mem_image]

end Cell120
