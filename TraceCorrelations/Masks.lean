module

public import TraceCorrelations.Model

/-! # Odd support and the square left over -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace TraceCorrelations
@[expose] public section


theorem d_bounds {d : ℤ} (hd : d ∈ D) : -2 ≤ d ∧ d ≤ 2 ∧ d ≠ 0 := by
  simp only [D, mem_insert, mem_singleton] at hd
  omega

theorem win {i : Label} {H : ℕ} : i ∈ window H ↔ i.1 < H ∧ i.2 ∈ D := by
  simp [window]

theorem width (H : ℕ) : #(window H) = 3*H := by
  rw [window, card_product, card_range, show #D=3 by decide, mul_comm]

theorem obs_ok {i : Label} (hi : i.2 ∈ D) (n : ℕ) :
    0 < obs n i ∧ (obs n i : ℤ) = (point i n : ℤ)^2-i.2 := by
  have hx : 2 ≤ (point i n : ℤ) := by unfold point; omega
  have h : 0 < (point i n : ℤ)^2-i.2 := by nlinarith [(d_bounds hi).2.1]
  exact ⟨by unfold obs; omega, Int.toNat_of_nonneg h.le⟩

theorem value_pos {H : ℕ} {J : Finset Label} (hJ : J ⊆ window H) (n : ℕ) :
    0 < value J n :=
  prod_pos fun _ hi => (obs_ok (win.mp (hJ hi)).2 n).1

theorem mem_mask {p m : ℕ} : p ∈ mask m ↔ Odd (m.factorization p) := by
  rw [mask, mem_filter]
  refine and_iff_right_of_imp fun h => ?_
  have hn : m.factorization p ≠ 0 := by rw [Nat.odd_iff] at h; omega
  exact (show m.factorization.support=m.primeFactors from Nat.support_factorization _ ) ▸
    (Finsupp.mem_support_iff.mpr hn)

theorem odd_support {a b : ℕ} (ha : Squarefree a) (hb : 0 < b) :
    mask (b^2*a) = a.primeFactors := by
  ext p
  rw [mem_mask, Nat.factorization_mul (by positivity) ha.ne_zero,
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.odd_iff]
  by_cases h : p ∈ a.primeFactors
  · obtain ⟨hp,hpa,_⟩ := Nat.mem_primeFactors.mp h
    rw [Nat.factorization_eq_one_of_squarefree ha hp hpa]
    simp [Nat.add_mod, h]
  · have hz : a.factorization p = 0 := by
      by_contra ne
      exact h (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr ne)
    simp [hz,h]

/-- Equality of prime masks forces equality up to a rational square. -/
theorem mask_decompose {m : ℕ} (hm : 0 < m) :
    ∃ b : ℕ, 0 < b ∧ b^2*(∏ p ∈ mask m, p) = m := by
  obtain ⟨a,b,_,hb,rfl,hs⟩ := Nat.sq_mul_squarefree_of_pos hm
  exact ⟨b,hb,by rw [odd_support hs hb, Nat.prod_primeFactors_of_squarefree hs]⟩

theorem mask_le {m : ℕ} (hm : 0 < m) : (∏ p ∈ mask m, p) ≤ m := by
  obtain ⟨b,hb,e⟩ := mask_decompose hm
  exact Nat.le_of_dvd hm ⟨b^2,by rw [mul_comm, e]⟩

theorem mask_pair {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (e : mask m = mask n) :
    ∃ z : ℕ, z^2 = m*n := by
  obtain ⟨a,_,h⟩ := mask_decompose hm
  obtain ⟨b,_,g⟩ := mask_decompose hn
  rw [e] at h
  exact ⟨a*b*(∏ p ∈ mask n, p),by conv_rhs => rw [← g, ← h]
                                  ring⟩

end
end TraceCorrelations
end
