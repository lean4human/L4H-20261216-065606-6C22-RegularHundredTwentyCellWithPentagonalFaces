import Corners
import Symmetries

namespace Cell120

open Symmetry

noncomputable def supportLevel : ℝ := Vect.bound.eval
noncomputable def gap : ℝ := (Golden.sub Vect.bound (-2,4)).eval
noncomputable def aRoot (i : Fin 4) : Point := (Vect.activeRoots i).real

theorem gap_pos : 0 < gap := by
  change 0 < (Golden.sub ((2,2) : Golden) (-2,4)).eval
  unfold Golden.sub Golden.add Golden.neg Golden.eval Golden.phi
  norm_num
  have h : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3)).mpr (by norm_num)
  linarith

theorem aroot_mem (i : Fin 4) : aRoot i ∈ roots :=
  mem_roots.mpr ⟨Vect.activeRoots i, List.contains_iff_mem.mp (Vect.active_roots_mem i), rfl⟩

theorem seed_mem : Vect.seed.real ∈ vertices := by
  have h : Vect.seed ∈ Vect.vertexList.filter Vect.inChamber := by
    rw [Vect.vertex_chamber]
    exact List.mem_singleton.mpr rfl
  exact mem_vertices.mpr ⟨Vect.seed, (List.mem_filter.mp h).1, rfl⟩

theorem dot_seed (i : Fin 4) : dotLin (aRoot i) Vect.seed.real = supportLevel := by
  rw [aRoot, dot_real, Vect.active_at_seed_check, supportLevel]

theorem dot_neighbor (i j : Fin 4) :
    dotLin (aRoot i) (Vect.neighbors j).real = supportLevel - if i = j then gap else 0 := by
  rw [aRoot, dot_real, Vect.active_neighbor_check]
  split_ifs <;> simp [gap, supportLevel]

theorem dot_bound {r x : Point} (hr : r ∈ roots) (hx : x ∈ vertices) :
    dotLin r x ≤ supportLevel := by
  obtain ⟨g, he⟩ := vertex_to_seed hx
  obtain ⟨n, hn, hm⟩ := mem_roots.mp ((g.root_iff r).mpr hr)
  rw [← g.orthogonal, he, ← hm, dot_real]
  have h := (Golden.nonneg_iff _).mp (List.all_eq_true.mp Vect.seed_bound_check n hn)
  simpa [supportLevel] using h

theorem root_active_at_seed {r : Point} (hr : r ∈ roots)
    (h : dotLin r Vect.seed.real = supportLevel) : ∃ i : Fin 4, r = aRoot i := by
  obtain ⟨n, hn, rfl⟩ := mem_roots.mp hr
  rw [dot_real] at h
  have hd : Vect.dot n Vect.seed = Vect.bound := Golden.eval_injective h
  have hm : n ∈ Vect.rootList.filter (fun r => Vect.dot r Vect.seed == Vect.bound) :=
    List.mem_filter.mpr ⟨hn, beq_iff_eq.mpr hd⟩
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp
    (List.contains_iff_mem.mp (List.all_eq_true.mp Vect.active_seed_complete n hm))
  exact ⟨i, congrArg Vect.real hi.symm⟩

theorem aRoot_inj : Function.Injective aRoot := by
  intro i j he
  by_contra hn
  have hd := congrArg (fun r => dotLin r (Vect.neighbors i).real) he
  simp only [dot_neighbor, ite_eq_right (Ne.symm hn), sub_zero, sub_eq_self] at hd
  exact gap_pos.ne' hd

noncomputable def seedMap : Point →ₗ[ℝ] Point :=
  LinearMap.pi (fun i => dotLin (aRoot i))

@[simp] theorem seedMap_apply (x : Point) (i : Fin 4) : seedMap x i = dotLin (aRoot i) x := rfl

noncomputable def seedCoords : Point ≃ₗ[ℝ] Point := by
  apply LinearEquiv.ofBijective seedMap
  suffices hs : Function.Surjective seedMap from
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hs, hs⟩
  intro x
  refine ⟨∑ i : Fin 4, (x i / gap) • (Vect.seed.real - (Vect.neighbors i).real), ?_⟩
  ext j
  have he (i : Fin 4) :
      seedMap (Vect.seed.real - (Vect.neighbors i).real) j =
        if j = i then gap else 0 := by
    rw [seedMap_apply, map_sub, dot_seed, dot_neighbor]
    ring
  rw [map_sum, Finset.sum_apply]
  simp_rw [map_smul, Pi.smul_apply, smul_eq_mul, he, mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, div_mul_cancel₀ _ gap_pos.ne']

@[simp] theorem seedCoords_apply (x : Point) (i : Fin 4) :
    seedCoords x i = dotLin (aRoot i) x := rfl

noncomputable def seedCorner : Corner vertices Vect.seed.real where
  coords := seedCoords
  delta := gap
  delta_pos := gap_pos
  vertex_mem := seed_mem
  bounds x hx i := by
    rw [seedCoords_apply, seedCoords_apply, dot_seed]
    exact dot_bound (aroot_mem i) hx
  neighbor_mem i := by
    have he : Vect.seed.real - gap • seedCoords.symm (Pi.single i 1)
        = (Vect.neighbors i).real := by
      apply seedCoords.injective
      ext j
      rw [map_sub, map_smul, LinearEquiv.apply_symm_apply, Pi.sub_apply, Pi.smul_apply, seedCoords_apply,
        seedCoords_apply, dot_seed, dot_neighbor, smul_eq_mul, Pi.single_apply]
      split_ifs <;> simp_all
    rw [he]
    exact mem_vertices.mpr ⟨Vect.neighbors i, List.contains_iff_mem.mp (Vect.neighbors_mem i), rfl⟩

noncomputable def cornerAt {v : Point} (g : Symmetry) (hv : g.linear v = Vect.seed.real) :
    Corner vertices v where
  coords := g.linear.trans seedCoords
  delta := gap
  delta_pos := gap_pos
  vertex_mem := (g.vertex_iff v).mp (hv ▸ seed_mem)
  bounds x hx i := by
    change seedCoords (g.linear x) i ≤ seedCoords (g.linear v) i
    rw [hv]
    exact seedCorner.bounds _ ((g.vertex_iff x).mpr hx) i
  neighbor_mem i := by
    apply (g.vertex_iff _).mp
    simp only [map_sub, map_smul, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply, hv]
    exact seedCorner.neighbor_mem i

theorem cornerAt_coord {v : Point} (g : Symmetry) (hv : g.linear v = Vect.seed.real)
    (x : Point) (i : Fin 4) :
    (cornerAt g hv).coords x i = dotLin (g.linear.symm (aRoot i)) x := by
  change dotLin (aRoot i) (g.linear x) = _
  simpa only [LinearEquiv.apply_symm_apply] using g.orthogonal (g.linear.symm (aRoot i)) x

end Cell120
