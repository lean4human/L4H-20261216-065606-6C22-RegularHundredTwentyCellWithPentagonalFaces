import Corners
import Mathlib.Data.Finset.Fin

namespace Cell120
open Finset

theorem card_sdiff_one {A B : Finset (Fin 4)} (h : B ⊆ A)
    (hc : A.card = B.card + 1) : ∃ x : Fin 4, x ∉ B ∧ A = insert x B := by
  classical
  have hd : (A \ B).card = 1 := by rw [card_sdiff_of_subset h, hc]; omega
  obtain ⟨x, hx⟩ := card_eq_one.mp hd
  have hx' : x ∈ A \ B := by simp [hx]
  have he := sdiff_union_of_subset h
  rw [hx, singleton_union] at he
  exact ⟨x, (mem_sdiff.mp hx').2, he.symm⟩

theorem chain_has_order (I : Fin 4 → Finset (Fin 4)) (hc : ∀ i, (I i).card = 4 - i.val)
    (hs : ∀ i j, i ≤ j → I j ⊆ I i) :
    ∃ p : Equiv.Perm (Fin 4), ∀ i j, j ∈ I i ↔ (p j).val < 4 - i.val := by
  classical
  obtain ⟨a, ha⟩ := card_eq_one.mp (hc 3)
  obtain ⟨b, hb, he₂⟩ := card_sdiff_one (hs 2 3 (by decide)) (by rw [hc, hc]; decide)
  obtain ⟨c, hc', he₁⟩ := card_sdiff_one (hs 1 2 (by decide)) (by rw [hc, hc]; decide)
  obtain ⟨d, hd, he₀⟩ := card_sdiff_one (hs 0 1 (by decide)) (by rw [hc, hc]; decide)
  rw [ha] at hb he₂
  rw [he₂] at hc' he₁
  rw [he₁] at hd he₀
  simp only [mem_insert, mem_singleton, not_or] at hb hc' hd
  let q : Fin 4 → Fin 4 := ![a,b,c,d]
  have hq : Function.Injective q := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [q, Ne.symm hb, Ne.symm hc'.1, Ne.symm hc'.2, Ne.symm hd.1, Ne.symm hd.2.1, Ne.symm hd.2.2]
  let p : Equiv.Perm (Fin 4) :=
    (Equiv.ofBijective q ⟨hq, Finite.surjective_of_injective hq⟩).symm
  refine ⟨p, fun i j => ?_⟩
  obtain ⟨k, rfl⟩ := p.symm.surjective j
  rw [Equiv.apply_symm_apply]
  change q k ∈ I i ↔ k.val < 4 - i.val
  fin_cases i <;> fin_cases k <;>
    simp_all [q, Ne.symm hb, Ne.symm hc'.1, Ne.symm hc'.2,
      Ne.symm hd.1, Ne.symm hd.2.1, Ne.symm hd.2.2]

end Cell120
