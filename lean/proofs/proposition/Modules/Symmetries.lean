import Orthogonal
import Incidence

namespace Cell120

noncomputable def vertices : Finset Point := Vect.vertexList.toFinset.map
  ⟨Vect.real, Vect.real_injective⟩
noncomputable def roots : Finset Point := Vect.rootList.toFinset.map
  ⟨Vect.real, Vect.real_injective⟩

theorem mem_vertices {x : Point} : x ∈ vertices ↔
    ∃ v ∈ Vect.vertexList, v.real = x := by
  simp [vertices]

theorem mem_roots {x : Point} : x ∈ roots ↔ ∃ r ∈ Vect.rootList, r.real = x := by
  simp [roots]

theorem dot_real (x y : Vect) : dotLin x.real y.real = (Vect.dot x y).eval :=
  (Vect.eval_dot x y).symm

structure Symmetry where
  linear : Point ≃ₗ[ℝ] Point
  orthogonal : ∀ x y, dotLin (linear x) (linear y) = dotLin x y
  vertex_iff : ∀ x, linear x ∈ vertices ↔ x ∈ vertices
  root_iff : ∀ x, linear x ∈ roots ↔ x ∈ roots

namespace Symmetry

noncomputable def refl : Symmetry :=
  ⟨LinearEquiv.refl _ _, fun _ _ => rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

noncomputable def trans (g h : Symmetry) : Symmetry where
  linear := g.linear.trans h.linear
  orthogonal x y := (h.orthogonal (g.linear x) (g.linear y)).trans (g.orthogonal x y)
  vertex_iff x := (h.vertex_iff (g.linear x)).trans (g.vertex_iff x)
  root_iff x := (h.root_iff (g.linear x)).trans (g.root_iff x)

noncomputable def symm (g : Symmetry) : Symmetry where
  linear := g.linear.symm
  orthogonal x y := by
    simpa only [LinearEquiv.apply_symm_apply] using (g.orthogonal (g.linear.symm x)
      (g.linear.symm y)).symm
  vertex_iff x := by
    simpa only [LinearEquiv.apply_symm_apply] using (g.vertex_iff (g.linear.symm x)).symm
  root_iff x := by
    simpa only [LinearEquiv.apply_symm_apply] using (g.root_iff (g.linear.symm x)).symm

theorem reflectionNorm {n : Vect} (hn : n ∈ Vect.reflectionNormals) :
    dotLin n.real n.real = 4 := by
  rw [dot_real, beq_iff_eq.mp (List.all_eq_true.mp Vect.norm_check n hn)]
  norm_num [Golden.eval]

theorem reflect_mem_set (xs : List Vect) {n : Vect} (hn : n ∈ Vect.reflectionNormals)
    (hc : ∀ v ∈ xs, (Vect.dot n v).isEven = true ∧ Vect.reflect n v ∈ xs) {x : Point}
    (hx : ∃ v ∈ xs, v.real = x) :
    ∃ v ∈ xs, v.real = reflection n.real (reflectionNorm hn) x := by
  obtain ⟨v, hv, rfl⟩ := hx
  obtain ⟨he, hr⟩ := hc v hv
  refine ⟨Vect.reflect n v, hr, ?_⟩
  funext i
  rw [Vect.reflect_real he, reflection_apply]
  rfl

noncomputable def reflect {n : Vect} (hn : n ∈ Vect.reflectionNormals) : Symmetry where
  linear := reflection n.real (reflectionNorm hn)
  orthogonal := reflection_orthogonal n.real _
  vertex_iff x := by
    have f (y : Point) (hy : y ∈ vertices) :
        reflection n.real (reflectionNorm hn) y ∈ vertices :=
      mem_vertices.mpr (reflect_mem_set Vect.vertexList hn
        (fun _ hv => Vect.vertex_reflect hn hv) (mem_vertices.mp hy))
    exact ⟨fun hx => by
      have h := f _ hx
      change reflectMap n.real (reflectMap n.real x) ∈ vertices at h
      rwa [reflectMap_invol _ (reflectionNorm hn) x] at h, f x⟩
  root_iff x := by
    have f (y : Point) (hy : y ∈ roots) : reflection n.real (reflectionNorm hn) y ∈ roots :=
      mem_roots.mpr (reflect_mem_set Vect.rootList hn
        (fun _ hv => Vect.root_reflect hn hv) (mem_roots.mp hy))
    exact ⟨fun hx => by
      have h := f _ hx
      change reflectMap n.real (reflectMap n.real x) ∈ roots at h
      rwa [reflectMap_invol _ (reflectionNorm hn) x] at h, f x⟩

theorem dot_interior_pos (n : Vect) (hn : n ∈ Vect.chamberNormals) :
    0 < dotLin n.real Vect.chamberInterior.real := by
  have h := List.all_eq_true.mp Vect.interior_check n hn
  have h' : (Vect.dot n Vect.chamberInterior).neg.nonneg ≠ true := by simpa using h
  rw [dot_real]
  have hh : ¬ 0 ≤ (Vect.dot n Vect.chamberInterior).neg.eval :=
    fun h => h' ((Golden.nonneg_iff _).mpr h)
  simpa using hh

theorem chamber_max (A : Finset Point)
    (hA : ∀ (g : Symmetry) x, g.linear x ∈ A ↔ x ∈ A) {x : Point} (hx : x ∈ A) :
    ∃ g : Symmetry, ∀ n ∈ Vect.chamberNormals, 0 ≤ dotLin n.real (g.linear x) := by
  classical
  let orbit := A.filter (fun y => ∃ g : Symmetry, g.linear x = y)
  have ne : orbit.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, refl, rfl⟩⟩
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image orbit (dotLin Vect.chamberInterior.real) ne
  obtain ⟨hyA, g, rfl⟩ := Finset.mem_filter.mp hy
  refine ⟨g, fun n hn => ?_⟩
  have hn' : n ∈ Vect.reflectionNormals := List.mem_append_left _ hn
  let k := reflect hn'
  have hreach : k.linear (g.linear x) ∈ orbit :=
    Finset.mem_filter.mpr ⟨(hA k _).mpr hyA, g.trans k, rfl⟩
  have hineq := hmax _ hreach
  have hd : 0 < dotLin Vect.chamberInterior.real n.real :=
    (dot_comm _ _).symm ▸ dot_interior_pos n hn
  change dotLin Vect.chamberInterior.real
    (reflection n.real (reflectionNorm hn') (g.linear x)) ≤ _ at hineq
  rw [reflection_apply, map_sub, map_smul, smul_eq_mul, sub_le_self_iff] at hineq
  have h := nonneg_of_mul_nonneg_left hineq hd
  linarith only [h]

theorem inChamber_real {v : Vect} (h : ∀ n ∈ Vect.chamberNormals,
    0 ≤ dotLin n.real v.real) : Vect.inChamber v = true := by
  exact List.all_eq_true.mpr (fun n hn => (Golden.nonneg_iff _).mpr
    ((dot_real _ _).subst (h n hn)))

theorem vertex_to_seed {x : Point} (hx : x ∈ vertices) :
    ∃ g : Symmetry, g.linear x = Vect.seed.real := by
  obtain ⟨g, hg⟩ := chamber_max vertices (fun k => k.vertex_iff) hx
  obtain ⟨v, hv, he⟩ := mem_vertices.mp ((g.vertex_iff x).mpr hx)
  have hm := List.mem_filter.mpr ⟨hv, inChamber_real (he ▸ hg)⟩
  rw [Vect.vertex_chamber, List.mem_singleton] at hm
  exact ⟨g, he.symm.trans (congrArg Vect.real hm)⟩

theorem root_to_seed_root {x : Point} (hx : x ∈ roots) :
    ∃ g : Symmetry, g.linear x = (Vect.activeRoots 3).real := by
  obtain ⟨g, hg⟩ := chamber_max roots (fun k => k.root_iff) hx
  obtain ⟨r, hr, he⟩ := mem_roots.mp ((g.root_iff x).mpr hx)
  have hm := List.mem_filter.mpr ⟨hr, inChamber_real (he ▸ hg)⟩
  rw [Vect.root_chamber, List.mem_singleton] at hm
  exact ⟨g, he.symm.trans (congrArg Vect.real hm)⟩

end Symmetry
end Cell120
