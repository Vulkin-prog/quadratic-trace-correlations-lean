module

public import TraceCorrelations.Support

/-! # Finite Rankin estimate for a sparse pool, without distribution theorems -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace TraceCorrelations
@[expose] public section


/-- The cost of summing weights over an arbitrary set of nonzero integers. -/
theorem rankin_sum (P : Finset ℕ) {s y : ℝ} (hs : 0 ≤ s) (hy : 0 < y) :
    ∑ p ∈ P.erase 0, (p:ℝ)^(-s) ≤ y+1+#P / y^s := by
  let A := P.erase 0
  have hh : A.filter (fun p : ℕ => (p:ℝ) < y) ⊆ range ⌈y⌉₊ := by
    exact fun _ hp => mem_range.mpr (Nat.lt_ceil.mpr (mem_filter.mp hp).2)
  have hc := card_le_card hh
  rw [card_range] at hc
  calc
    _ ≤ ∑ p ∈ A, ((if (p:ℝ) < y then 1 else 0)+(y^s)⁻¹) := by
      apply sum_le_sum
      intro p hp
      split_ifs with h
      · have hp1 : (1:ℝ) ≤ p := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mem_erase.mp hp).1
        have hb := Real.rpow_le_rpow_of_nonpos zero_lt_one hp1 (neg_nonpos.mpr hs)
        rw [Real.one_rpow] at hb
        exact hb.trans (le_add_of_nonneg_right (by positivity))
      · rw [zero_add, ← Real.rpow_neg hy.le]
        exact Real.rpow_le_rpow_of_nonpos hy (le_of_not_gt h) (neg_nonpos.mpr hs)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
        mul_one, div_eq_mul_inv]
      exact add_le_add ((Nat.cast_le.mpr hc).trans (Nat.ceil_lt_add_one hy.le).le)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset _ _))) (by positivity))

/-- Finite, uniform in the contents of the pool. The pool may include zero. -/
theorem rankin (P : Finset ℕ) (X : ℕ) {s y : ℝ} (hs : 0 ≤ s) (hy : 0 < y) :
    (#(small P X) : ℝ) ≤ (X:ℝ)^s * exp (y+1+#P / y^s) := by
  let f := fun (A : Finset ℕ) => ∏ p ∈ A, (p:ℝ)^(-s)
  calc
    _ = ∑ _A ∈ small P X, (1:ℝ) := by simp
    _ ≤ ∑ A ∈ small P X, (X:ℝ)^s * f A := by
      refine sum_le_sum fun A hA => ?_
      obtain ⟨ha,hb⟩ := mem_filter.mp hA
      have ht : (0:ℝ) < ∏ p ∈ A, (p:ℝ) := by
        apply prod_pos
        intro p hp
        exact_mod_cast Nat.pos_of_ne_zero (mem_erase.mp (mem_powerset.mp ha hp)).1
      have hv : (∏ p ∈ A, (p:ℝ)) ≤ X := by rw [← Nat.cast_prod]; exact Nat.cast_le.mpr hb
      unfold f
      rw [Real.finsetProd_rpow A _ (fun _ _ => by positivity), Real.rpow_neg ht.le, ← div_eq_mul_inv]
      exact (one_le_div (by positivity)).mpr (Real.rpow_le_rpow ht.le hv hs)
    _ ≤ (X:ℝ)^s * ∑ A ∈ (P.erase 0).powerset, f A := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
        prod_nonneg fun _ _ => by positivity
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans ?_ (Real.exp_le_exp.mpr (rankin_sum P hs hy))
      unfold f
      rw [← prod_one_add, Real.exp_sum]
      exact prod_le_prod₀ (fun _ _ => by positivity)
        fun p _ => by rw [add_comm]; exact Real.add_one_le_exp _

theorem fibre_rankin {H T n : ℕ} {J : Finset Label} {i : Label}
    (hJ : J ⊆ window H) (hi : i ∈ J) (S : Finset ℕ) (hn : n ∈ range T)
    {s y : ℝ} (hs : 0 ≤ s) (hy : 0 < y) :
    (#(fibre T S J (cls S (value J n))) : ℝ) ≤
      ((T+H+2:ℝ)^2)^s * exp (y+1+((#S:ℝ)+18*H*(Nat.log 2 (T+H+2)+1:ℝ))/y^s) *
      (Nat.log 2 (T+H)+1:ℝ) := by
  let b := cls S (value J n)
  have hv := Nat.cast_le (α:=ℝ) |>.mpr (small_fibre (T:=T) hJ hi S b)
  push_cast at hv
  refine hv.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hu := rankin (pool S b J i) ((T+H+2)^2) hs hy
  push_cast at hu
  refine hu.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add le_rfl
    (div_le_div_of_nonneg_right ?_ (by positivity)))) (by positivity))
  exact_mod_cast pool_size hJ hi S hn

/-- Uniform estimate for the maximum in §6, including empty edge cases. -/
theorem mult_rankin (H T : ℕ) (S : Finset ℕ) {s y : ℝ} (hs : 0 ≤ s) (hy : 0 < y) :
    (mult H T S : ℝ) ≤
      ((T+H+2:ℝ)^2)^s * exp (y+1+((#S:ℝ)+18*H*(Nat.log 2 (T+H+2)+1:ℝ))/y^s) *
      (Nat.log 2 (T+H)+1:ℝ) := by
  rw [← Nat.le_floor_iff (by positivity), mult, Finset.sup_le_iff]
  intro J hJ
  rw [Finset.sup_le_iff]
  intro n hn
  obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp (mem_erase.mp hJ).1
  exact Nat.le_floor (fibre_rankin (mem_powerset.mp (mem_erase.mp hJ).2) hi S hn hs hy)

end
end TraceCorrelations
end
