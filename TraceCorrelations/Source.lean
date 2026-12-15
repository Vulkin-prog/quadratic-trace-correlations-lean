module

public import TraceCorrelations.Masks

/-! # Multiplicative signs and the negative-coordinate convention for words -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace TraceCorrelations
public section


theorem unit_sq {x : ℝ} (h : x=1 ∨ x = -1) : x*x = 1 := by
  rcases h with rfl|rfl <;> norm_num

theorem unit_iff (x : ℝ) : x*x=1 ↔ x=1 ∨ x=-1 := by
  constructor
  · intro h
    rcases mul_eq_zero.mp (show (x-1)*(x+1)=0 by nlinarith) with a|a <;> [left; right] <;> linarith
  · exact unit_sq

theorem sign_binary {a : ℕ → ℝ} (ha : Binary a) : Binary (signAt a) := by
  intro n
  rw [← unit_iff, signAt, ← prod_mul_distrib]
  exact prod_eq_one fun p _ => unit_sq (ha p)

theorem mask_on (a : ℕ → ℝ) {n : ℕ} {P : Finset ℕ} (h : mask n ⊆ P) :
    signAt a n = ∏ p ∈ P, if Odd (n.factorization p) then a p else 1 := by
  rw [← prod_filter, show P.filter (fun p => Odd (n.factorization p)) = mask n from
    Finset.ext fun p => by rw [mem_filter, ← mem_mask]; exact and_iff_right_of_imp (fun hp => h hp)]
  rfl

theorem sign_source {a : ℕ → ℝ} (ha : Binary a) : Source (signAt a) := by
  refine ⟨fun n _ => sign_binary ha n, ?_⟩
  intro m n hm hn
  let P := mask (m*n) ∪ mask m ∪ mask n
  rw [mask_on a (P:=P) (by unfold P; exact (subset_union_left.trans subset_union_left)),
      mask_on a (n:=m) (P:=P) (by unfold P; exact (subset_union_right.trans subset_union_left)),
      mask_on a (n:=n) (P:=P) (by unfold P; exact subset_union_right), ← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro p _
  rw [Nat.factorization_mul hm.ne' hn.ne', Finsupp.add_apply]
  by_cases hx : Odd (m.factorization p) <;> by_cases hy : Odd (n.factorization p) <;>
    simp [Nat.odd_add,hx,hy,unit_sq (ha p)]

theorem sign_prime (a : ℕ → ℝ) {p : ℕ} (hp : p.Prime) : signAt a p = a p := by
  have : mask p = {p} := by
    simp [mask,hp.primeFactors,hp.factorization_self]
  simp [signAt,this]

theorem flip_binary {a : ℕ → ℝ} (ha : Binary a) (p : ℕ) : Binary (flipAt p a) := by
  intro q
  unfold flipAt
  split <;> rcases ha q with h|h <;> simp [h]

theorem sign_flip (p : ℕ) (a : ℕ → ℝ) (m : ℕ) :
    signAt (flipAt p a) m = if p ∈ mask m then -signAt a m else signAt a m := by
  unfold signAt
  have he : ∏ q ∈ (mask m).erase p, flipAt p a q = ∏ q ∈ (mask m).erase p, a q :=
    prod_congr rfl fun q h => ite_eq_right (mem_erase.mp h).1
  split_ifs with h
  · rw [← mul_prod_erase _ _ h, ← mul_prod_erase _ a h,he]
    simp [flipAt]
  · rwa [erase_eq_of_notMem h] at he

theorem word_ok (H : ℕ) (h : ℕ → ℝ) (n : ℕ) : word H h n ∈ (window H).powerset :=
  mem_powerset.mpr (filter_subset _ _)

theorem coord_value {h : ℕ → ℝ} (hh : Source h) {H : ℕ} {i : Label}
    (hi : i ∈ window H) (n : ℕ) : coord (word H h n) i = h (obs n i) := by
  rcases hh.1 _ (obs_ok (win.mp hi).2 n).1 with e|e <;> norm_num [coord, word,hi,e]

theorem tests {H : ℕ} {J : Finset Label} (hJ : J ⊆ window H) {h : ℕ → ℝ} (hh : Source h)
    (n : ℕ) : walsh (word H h n) J = h (value J n) := by
  induction J using Finset.induction_on with
  | empty =>
    have : h 1 = h 1*h 1 := by simpa using hh.2 1 1 (by decide) (by decide)
    simpa [walsh,value] using (this.trans (unit_sq (hh.1 _ (by decide)))).symm
  | @insert i J hi ih =>
    obtain ⟨ha,hb⟩ := insert_subset_iff.mp hJ
    rw [walsh, prod_insert hi, coord_value hh ha]
    change h (obs n i) * walsh (word H h n) J = _
    rw [ih hb,value,value,prod_insert hi]
    exact (hh.2 _ _ (obs_ok (win.mp ha).2 n).1 (value_pos hb n)).symm

end
end TraceCorrelations
end
