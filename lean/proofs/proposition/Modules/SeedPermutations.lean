import CellCorners
import Mathlib.GroupTheory.Perm.Sign

namespace Cell120

open Symmetry

def swapNormals (i : Fin 3) : Vect := ![Vect.flipThird, Vect.swapNormal, Vect.flipFourth] i

theorem swap_normals_mem (i : Fin 3) : swapNormals i ∈ Vect.reflectionNormals := by
  fin_cases i <;> decide

theorem swap_roots_check (i : Fin 3) (j : Fin 4) :
    (Vect.dot (swapNormals i) (Vect.activeRoots j)).isEven = true ∧
    Vect.reflect (swapNormals i) (Vect.activeRoots j) =
      Vect.activeRoots (Equiv.swap i.castSucc i.succ j) := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem swap_seed_check (i : Fin 3) :
    (Vect.dot (swapNormals i) Vect.seed).isEven = true ∧
      Vect.reflect (swapNormals i) Vect.seed = Vect.seed := by
  fin_cases i <;> decide +kernel

theorem reflect_apply_eval {n u : Vect} (hn : n ∈ Vect.reflectionNormals)
    (hu : (Vect.dot n u).isEven = true) :
    (reflect hn).linear u.real = (Vect.reflect n u).real := by
  funext k
  change reflection n.real (reflectionNorm hn) u.real k = _
  rw [reflection_apply, Vect.reflect_real hu]
  rfl

theorem realize_perm (p : Equiv.Perm (Fin 4)) :
    ∃ g : Symmetry, g.linear Vect.seed.real = Vect.seed.real ∧
      ∀ i, g.linear (aRoot i) = aRoot (p i) := by
  let gen : Set (Equiv.Perm (Fin 4)) := Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ
  have hp : p ∈ Submonoid.closure gen := by
    change p ∈ Submonoid.closure (Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ)
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top _
  induction hp using Submonoid.closure_induction with
  | mem p hp =>
    obtain ⟨i, rfl⟩ := hp
    refine ⟨reflect (swap_normals_mem i), ?_, fun j => ?_⟩
    · rw [reflect_apply_eval _ (swap_seed_check i).1, (swap_seed_check i).2]
    · rw [aRoot, reflect_apply_eval _ (swap_roots_check i j).1, (swap_roots_check i j).2, aRoot]
  | one => exact ⟨refl, rfl, fun _ => rfl⟩
  | mul p q _ _ hp hq =>
    obtain ⟨g, hg, hg'⟩ := hp
    obtain ⟨h, hh, hh'⟩ := hq
    refine ⟨h.trans g, ?_, fun i => ?_⟩
    · change g.linear (h.linear Vect.seed.real) = _
      rw [hh, hg]
    · change g.linear (h.linear (aRoot i)) = aRoot (p (q i))
      rw [hh', hg']

theorem root_to_first {r : Point} (hr : r ∈ roots) :
    ∃ g : Symmetry, g.linear r = aRoot 0 := by
  obtain ⟨g, hg⟩ := root_to_seed_root hr
  obtain ⟨h, _, hh⟩ := realize_perm (Equiv.swap 3 0)
  refine ⟨g.trans h, ?_⟩
  change h.linear (g.linear r) = _
  rw [hg, ← show aRoot 3 = (Vect.activeRoots 3).real from rfl, hh, Equiv.swap_apply_left]

end Cell120
