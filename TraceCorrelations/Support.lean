module

public import TraceCorrelations.Gap
public import TraceCorrelations.Elimination

/-! # A common prime pool for all quadratic twists in a fibre -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace TraceCorrelations
@[expose] public section


/-- An odd prime exponent is seen by the product unless another label
contributes the same prime. This includes the prime two. -/
theorem in_pool {H n : ℕ} {J : Finset Label} {i : Label}
    (hJ : J ⊆ window H) (hi : i ∈ J) (S : Finset ℕ) :
    mask (obs n i) ⊆ pool S (cls S (value J n)) J i := by
  intro p hp
  obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
  rw [pool, mem_union, mem_union]
  by_cases hc : ∃ j ∈ J, j ≠ i ∧ p ∣ obs n j
  · obtain ⟨j,hj,hneq,hjp⟩ := hc
    have a := (win.mp (hJ hi)).2
    have b := (win.mp (hJ hj)).2
    have e : elim i j ≠ 0 := fun h => hneq (elim_zero a b h).symm
    exact Or.inr (mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hneq,hj⟩,
      Nat.mem_primeFactors.mpr ⟨hpr,elim_dvd a b hpd hjp,by omega⟩⟩)
  left
  refine or_iff_not_imp_left.mpr fun hs => mem_sdiff.mpr ⟨?_,hs⟩
  have ht : ∀ j ∈ J, obs n j ≠ 0 := fun _ hj => (obs_ok (win.mp (hJ hj)).2 n).1.ne'
  rw [mem_mask, value, Nat.factorization_prod_apply ht, sum_eq_single_of_mem i hi]
  · exact mem_mask.mp hp
  · exact fun j hj h => Nat.factorization_eq_zero_of_not_dvd fun h' => hc ⟨j,hj,h,h'⟩

theorem pool_fibre {H T n : ℕ} {J : Finset Label} {i : Label} {S b : Finset ℕ}
    (hJ : J ⊆ window H) (hi : i ∈ J) (hn : n ∈ fibre T S J b) :
    mask (obs n i) ∈ small (pool S b J i) ((T+H+2)^2) := by
  obtain ⟨ht,rfl⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,
    (mask_le (obs_ok (win.mp (hJ hi)).2 n).1).trans (obs_le (hJ hi) ht)⟩
  exact fun p hp => mem_erase.mpr
    ⟨(Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).ne_zero, in_pool hJ hi S hp⟩

/-- A finite multiplicity bound with no Diophantine input. -/
theorem small_fibre {H T : ℕ} {J : Finset Label} {i : Label}
    (hJ : J ⊆ window H) (hi : i ∈ J) (S b : Finset ℕ) :
    #(fibre T S J b) ≤ #(small (pool S b J i) ((T+H+2)^2)) * (Nat.log 2 (T+H)+1) := by
  rw [← card_range (Nat.log 2 (T+H)+1), ← card_product]
  refine card_le_card_of_injOn (fun n => (mask (obs n i), Nat.log 2 (point i n))) ?_
    (shell_injective (win.mp (hJ hi)).2).injOn
  exact fun n hn => mem_product.mpr ⟨pool_fibre hJ hi hn,
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b:=2)
      (point_le (hJ hi) (mem_filter.mp hn).1)))⟩

theorem factor_count {m B k : ℕ} (hm : 0 < m) (h : m ≤ B^k) :
    #(m.primeFactors) ≤ k*(Nat.log 2 B+1) := by
  apply le_of_le_of_eq (b:=Nat.log 2 (2^(k*(Nat.log 2 B+1)))) _ (Nat.log_pow (by decide) _)
  apply Nat.le_log_of_pow_le (by decide)
  calc
    _ = ∏ _p ∈ m.primeFactors, 2 := by rw [prod_const]
    _ ≤ ∏ p ∈ m.primeFactors, p := prod_le_prod fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
    _ ≤ B^k := h
    _ ≤ _ := by
      rw [mul_comm k, pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) B).le _

theorem pool_size {H T n : ℕ} {J : Finset Label} {i : Label}
    (hJ : J ⊆ window H) (hi : i ∈ J) (S : Finset ℕ) (hn : n ∈ range T) :
    #(pool S (cls S (value J n)) J i) ≤ #S + 18*H*(Nat.log 2 (T+H+2)+1) := by
  let B := T+H+2
  let L := Nat.log 2 B+1
  have hw : #J ≤ 3*H := by simpa [width] using card_le_card hJ
  have hb : #(cls S (value J n)) ≤ 2*(3*H)*L := by
    have hv : value J n ≤ B^(2*(3*H)) := by
      rw [pow_mul]
      exact (prod_le_pow_card J (obs n) (B^2) (fun _ hj => obs_le (hJ hj) hn)).trans
        (Nat.pow_le_pow_right (by unfold B; positivity) hw)
    refine (card_le_card ?_).trans (factor_count (value_pos hJ n) hv)
    exact fun p hp => (mem_filter.mp (mem_sdiff.mp hp).1).1
  have hc : #((J.erase i).biUnion fun j => (elim i j).natAbs.primeFactors) ≤ 3*H*(4*L) := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ ∈ J.erase i, 4*L := by
        apply sum_le_sum
        intro j hj
        obtain ⟨hne,hj'⟩ := mem_erase.mp hj
        have e : elim i j ≠ 0 := fun h => hne (elim_zero (win.mp (hJ hi)).2 (win.mp (hJ hj')).2 h).symm
        exact factor_count (by omega) ((elim_le (hJ hi) (hJ hj')).trans
          (Nat.pow_le_pow_left (show H+2 ≤ B by unfold B; omega) _))
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_le_card (erase_subset _ _)).trans hw)
  refine (card_union_le _ _).trans ((Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add_left hb _)) hc).trans ?_)
  change _ ≤ #S + 18*H*L
  exact le_of_eq (by ring)

end
end TraceCorrelations
end
