module

public import TraceCorrelations.Energy

/-! # The two children of a prescription and the exact cost of waiting -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace TraceCorrelations
public section


theorem split_class {S : Finset ℕ} {p : ℕ} (hp : p ∉ S) (m n : ℕ) :
    cls S m = cls S n ↔ cls (insert p S) m = cls (insert p S) n ∧
      (p ∈ mask m ↔ p ∈ mask n) := by
  constructor
  · intro h
    have a (q : ℕ) := Finset.ext_iff.mp h q
    simp only [cls, Finset.mem_sdiff] at a
    refine ⟨Finset.ext fun q => ?_,by simpa [hp] using a p⟩
    simp only [cls,Finset.mem_sdiff,mem_insert]
    have := a q
    tauto
  · rintro ⟨h,b⟩
    apply Finset.ext
    intro q
    have a := Finset.ext_iff.mp h q
    by_cases e : q=p
    · simp [e,cls,b]
    · simpa [cls,e] using a

theorem gram_pair {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) (h a : ℕ → ℝ)
    (H : ℕ) (J : Finset Label) (n m : ℕ) :
    gram (insert p S) h a H J n m + gram (insert p S) h (flipAt p a) H J n m =
      2*gram S h a H J n m := by
  by_cases x : p ∈ mask (value J n) <;> by_cases y : p ∈ mask (value J m) <;>
    simp only [gram,blocks,Prod.mk.injEq, split_class hp (value J n) (value J m),
      row,sign_flip,x,y] <;> split_ifs <;> first | ring1 | tauto

/-- Exact conditional mean, proved algebraically at every depth. -/
theorem branch {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) (h a : ℕ → ℝ) (H k : ℕ) :
    energy (insert p S) h a H k + energy (insert p S) h (flipAt p a) H k =
      2*energy S h a H k := by
  rw [energy,energy,energy,← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun J _ => tree_pair (gram_pair hp h a H J) k 0

theorem fixed_succ (S : Finset ℕ) (p : ℕ) : fixed S (p+1) = insert p (fixed S p) := by
  simp [fixed,range_add_one,union_insert]

/-- The older cylinder bound remains available if one prefers a denominator
involving only the original multiplicity. -/
theorem delayed (S : Finset ℕ) (h : ℕ → ℝ) {a : ℕ → ℝ} (ha : Binary a)
    (r H k : ℕ) :
    energy (fixed S r) h a H k ≤ workFactor H k * ((2:ℝ)^r * mult H (2^k) S) := by
  induction r with
  | zero => simpa [fixed] using normalized S h ha H k
  | succ r ih =>
    have e : energy (fixed S (r+1)) h a H k ≤ 2*energy (fixed S r) h a H k := by
      rw [fixed_succ]
      by_cases hp : r ∈ fixed S r
      · rw [insert_eq_of_mem hp]
        linarith [energy_pos (fixed S r) h a H k]
      · rw [← branch hp]
        exact le_add_of_nonneg_right (energy_pos _ _ _ _ _)
    rw [pow_succ]
    linarith

theorem settled {H k r : ℕ} {a b : ℕ → ℝ}
    (h : ℕ → ℝ) (S : Finset ℕ) (hr : (2^k+H+2)^2 < r)
    (he : ∀ p < r, a p = b p) :
    energy (fixed S r) h a H k = actual h b H k := by
  refine sum_congr rfl fun J hj => tree_congr (T:=2^k) ?_ (by simp)
  have hw := mem_powerset.mp (mem_erase.mp hj).2
  have hs (n : ℕ) (hn : n < 2^k) : ∀ p ∈ mask (value J n), p < r := by
    intro p hp
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
    obtain ⟨i,hi,hu⟩ := (hpr.prime.dvd_finsetProd_iff (obs n) (S:=J)).mp hd
    exact ((Nat.le_of_dvd (obs_ok (win.mp (hw hi)).2 n).1 hu).trans
      (obs_le (hw hi) (mem_range.mpr hn))).trans_lt hr
  have hem (n : ℕ) (hn : n < 2^k) : cls (fixed S r) (value J n) = ∅ := by
    exact sdiff_eq_empty_iff_subset.mpr fun p hp => mem_union_right _ (mem_range.mpr (hs n hn p hp))
  have her (n : ℕ) (hn : n < 2^k) : row J a n = row J b n :=
    prod_congr rfl fun p hp => he p (hs n hn p hp)
  intro n hn m hm
  simp [gram,blocks,hem n hn, hem m hm,her n hn,her m hm]

end
end TraceCorrelations
end
