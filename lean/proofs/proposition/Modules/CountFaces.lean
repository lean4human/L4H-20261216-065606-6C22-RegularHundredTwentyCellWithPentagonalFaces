import Regularity
import Cell120Counts

namespace Cell120
open Finset Symmetry

theorem roots_card : roots.card = 120 := by
  unfold roots
  rw [Finset.card_map]
  exact Vect.root_count

theorem faceFor_empty : faceFor ∅ = vertices := by
  ext x
  simp [mem_faceFor]

theorem vertex_dim : dim778 vertices = 4 := by
  rw [← faceFor_empty]
  have h : (faceFor ∅).Nonempty := by
    rw [faceFor_empty]
    exact ⟨_, seed_mem⟩
  simpa using (support_faceFor (empty_subset roots) h).2

theorem first_facet_nonempty : (faceFor {aRoot 0}).Nonempty :=
  ⟨Vect.seed.real, mem_faceFor.mpr ⟨seed_mem, by
    intro r hr
    rw [mem_singleton.mp hr, dot_seed]⟩⟩

theorem facet_nonempty {r : Point} (hr : r ∈ roots) : (faceFor {r}).Nonempty := by
  obtain ⟨g, hg⟩ := root_to_first hr
  have h := first_facet_nonempty
  have he : image g.linear ({r} : Finset Point) = {aRoot 0} := by
    simp [image, hg]
  rw [← he, ← image_faceFor, image, map_nonempty] at h
  exact h

theorem facet_count : f778 vertices 3 = 120 := by
  classical
  unfold f778
  have he : faces778 vertices 3 = roots.image (fun r => faceFor {r}) := by
    ext T
    constructor
    · intro hT
      obtain ⟨R, hR, h₄, hk, rfl⟩ := exists_normals_of_face hT
      have hc : R.card = 1 := by omega
      obtain ⟨r, rfl⟩ := card_eq_one.mp hc
      exact Finset.mem_image.mpr ⟨r, hR (mem_singleton_self _), rfl⟩
    · intro hT
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hT
      have h := support_faceFor (singleton_subset_iff.mpr hr) (facet_nonempty hr)
      exact mem_faces.mpr ⟨fun _ hx => (mem_faceFor.mp hx).1, h.1, by simpa using h.2⟩
  rw [he, card_image_of_injOn, roots_card]
  intro r hr s hs h
  exact singleton_injective (faceFor_inj_on (singleton_subset_iff.mpr hr)
    (singleton_subset_iff.mpr hs) (facet_nonempty hr) h)

theorem vertices_sphere (x : Point) (hx : x ∈ vertices) : dotLin x x = 8 := by
  obtain ⟨v, hv, rfl⟩ := mem_vertices.mp hx
  rw [dot_real, beq_iff_eq.mp (List.all_eq_true.mp Vect.seed_norm_check v hv)]
  norm_num [Golden.eval]

theorem first_ridge_eq :
    seedCorner.face {0,1} = (Vect.vertexList.filter Vect.onSeedRidge).toFinset.map
      ⟨Vect.real, Vect.real_injective⟩ := by
  classical
  ext x
  rw [Corner.mem_face]
  simp only [mem_map, List.mem_toFinset, List.mem_filter, mem_vertices, Function.Embedding.coeFn_mk,
    mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, seedCorner, seedCoords_apply, dot_seed]
  simp only [Vect.onSeedRidge, Vect.onSeedFacet, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, hv₀, hv₁⟩
    refine ⟨v, ⟨hv, ?_, ?_⟩, rfl⟩
    · exact Golden.eval_injective (by simpa only [aRoot, dot_real, supportLevel] using hv₀)
    · exact Golden.eval_injective (by simpa only [aRoot, dot_real, supportLevel] using hv₁)
  · rintro ⟨v, ⟨hv, hv₀, hv₁⟩, rfl⟩
    exact ⟨⟨v,hv,rfl⟩, by simp only [aRoot, dot_real, hv₀, supportLevel],
      by simp only [aRoot, dot_real, hv₁, supportLevel]⟩

theorem ridge_vertices {T : Finset Point} (hT : T ∈ faces778 vertices 2) : f778 T 0 = 5 := by
  obtain ⟨g, hg⟩ := face_to_seed_pair hT
  rw [f_zero_eq_card (fun x hx => vertices_sphere x ((mem_faces.mp hT).1 hx))]
  have hc := congrArg Finset.card hg
  rwa [image, card_map, first_ridge_eq, card_map, Vect.seed_ridge_count] at hc

noncomputable def facetRidgeRoots (r : Point) : Finset Point := by
  classical
  exact roots.filter fun s => s ≠ r ∧ (faceFor {r,s}).Nonempty

theorem faceFor_subset_reflects {R T : Finset Point} (hR : R ⊆ roots) (hT : T ⊆ roots)
    (hn : (faceFor R).Nonempty) (h : faceFor R ⊆ faceFor T) : T ⊆ R := by
  obtain ⟨v,hv⟩ := hn
  obtain ⟨g,hg⟩ := vertex_to_seed (mem_faceFor.mp hv).1
  obtain ⟨I,rfl⟩ := roots_cover hR hv g hg
  obtain ⟨J,rfl⟩ := roots_cover hT (h hv) g hg
  rw [← corner_faceFor g hg, ← corner_faceFor g hg] at h
  have hIJ := (cornerAt g hg).face_subset_face.mp h
  exact map_subset_map.mpr hIJ

theorem facet_ridges_eq {r : Point} (hr : r ∈ roots) :
    f778 (faceFor {r}) 2 = (facetRidgeRoots r).card := by
  classical
  unfold f778
  have he : faces778 (faceFor {r}) 2 =
      (facetRidgeRoots r).image (fun s => faceFor {r,s}) := by
    ext U
    constructor
    · intro hu
      obtain ⟨hus, hsup, hd⟩ := mem_faces.mp hu
      have hs := support_faceFor (singleton_subset_iff.mpr hr) (facet_nonempty hr)
      have hU : U ∈ faces778 vertices 2 := mem_faces.mpr
        ⟨hus.trans (fun _ hx => (mem_faceFor.mp hx).1), face_of_face hus hs.1 hsup, hd⟩
      obtain ⟨R, hR, h₄, hk, rfl⟩ := exists_normals_of_face hU
      have hcard : R.card = 2 := by omega
      have hmem : r ∈ R :=
        faceFor_subset_reflects hR (singleton_subset_iff.mpr hr) hsup.1 hus (mem_singleton_self r)
      have hcard' : (R.erase r).card = 1 := by rw [card_erase_of_mem hmem, hcard]
      obtain ⟨s, hs'⟩ := card_eq_one.mp hcard'
      have he : R = {r,s} := by rw [← insert_erase hmem, hs']
      have hsr : s ≠ r := (mem_erase.mp (hs'.symm ▸ mem_singleton_self s)).1
      refine Finset.mem_image.mpr ⟨s, mem_filter.mpr ⟨hR (by simp [he]), hsr, he ▸ hsup.1⟩, ?_⟩
      rw [he]
    · intro hu
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hs', hne, hn⟩ := mem_filter.mp hs
      have hsub : ({r,s} : Finset Point) ⊆ roots := by
        simp [insert_subset_iff, hr, hs']
      have hu := support_faceFor hsub hn
      have hf : faceFor {r,s} ⊆ faceFor {r} := faceFor_subset (by simp)
      exact mem_faces.mpr ⟨hf, restrict_support (fun _ hx => (mem_faceFor.mp hx).1) hu.1,
        by simpa [card_insert_of_notMem, hne.symm] using hu.2⟩
  rw [he, card_image_of_injOn]
  intro s hs t ht h
  obtain ⟨hs', hsr, hn⟩ := mem_filter.mp hs
  obtain ⟨ht', htr, _⟩ := mem_filter.mp ht
  have hp : ({r,s} : Finset Point) = {r,t} :=
    faceFor_inj_on (by simp [insert_subset_iff, hr, hs']) (by simp [insert_subset_iff, hr, ht']) hn h
  have hst := hp ▸ (show s ∈ ({r,s} : Finset Point) by simp)
  exact (mem_insert.mp hst).resolve_left hsr |> mem_singleton.mp

theorem first_facet_ridge_roots_eq :
    facetRidgeRoots (aRoot 0) = (Vect.rootList.filter Vect.meetsSeedFacet).toFinset.map
      ⟨Vect.real, Vect.real_injective⟩ := by
  classical
  ext r
  simp only [facetRidgeRoots, mem_filter, mem_roots, mem_map, List.mem_toFinset, List.mem_filter,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hne, ⟨x, hx⟩⟩
    obtain ⟨hx, he⟩ := mem_faceFor.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_vertices.mp hx
    have h₀ : Vect.dot (Vect.activeRoots 0) v = Vect.bound :=
      Golden.eval_injective (by simpa only [aRoot, dot_real, supportLevel] using he _ (mem_insert_self _ _))
    have hs₀ : Vect.dot s v = Vect.bound :=
      Golden.eval_injective (by simpa only [dot_real, supportLevel] using he s.real (by simp))
    have hne' : s ≠ Vect.activeRoots 0 := fun h => hne (congrArg Vect.real h)
    exact ⟨s, ⟨hs, by
      simp only [Vect.meetsSeedFacet, Bool.and_eq_true, bne_iff_ne, List.any_eq_true]
      exact ⟨hne', v, List.mem_filter.mpr ⟨hv, by simp [Vect.onSeedFacet, h₀]⟩, by simp [hs₀]⟩⟩, rfl⟩
  · rintro ⟨s, ⟨hs, h⟩, rfl⟩
    simp only [Vect.meetsSeedFacet, Bool.and_eq_true, bne_iff_ne, List.any_eq_true] at h
    obtain ⟨hne, v, hv, hd⟩ := h
    obtain ⟨hv, h₀⟩ := List.mem_filter.mp hv
    refine ⟨⟨s,hs,rfl⟩, fun h => hne (Vect.real_injective h), ⟨v.real, mem_faceFor.mpr
      ⟨mem_vertices.mpr ⟨v,hv,rfl⟩, ?_⟩⟩⟩
    intro n hn
    rcases mem_insert.mp hn with rfl | hn
    · rw [aRoot, dot_real, supportLevel]
      exact congrArg Golden.eval (beq_iff_eq.mp h₀)
    · rw [mem_singleton.mp hn]
      rw [dot_real, supportLevel]
      exact congrArg Golden.eval (beq_iff_eq.mp hd)

theorem facet_ridges {U : Finset Point} (hU : U ∈ faces778 vertices 3) : f778 U 2 = 12 := by
  classical
  obtain ⟨R,hR,hcard,hk,rfl⟩ := exists_normals_of_face hU
  have hc : R.card = 1 := by omega
  obtain ⟨r,rfl⟩ := card_eq_one.mp hc
  obtain ⟨g,hg⟩ := root_to_first (hR (mem_singleton_self r))
  have hi : image g.linear (faceFor {r}) = faceFor {aRoot 0} := by
    rw [image_faceFor]
    simp [image, hg]
  rw [← image_f g.linear, hi, facet_ridges_eq (aroot_mem 0), first_facet_ridge_roots_eq, card_map,
    Vect.seed_facet_ridge_count]

end Cell120
