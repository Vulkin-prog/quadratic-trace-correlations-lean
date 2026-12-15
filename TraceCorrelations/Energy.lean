module

public import TraceCorrelations.Source
public import TraceCorrelations.Prefixes
public import TraceCorrelations.Multiplicity

/-! # A finite formula for every conditional energy -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace TraceCorrelations
public section


theorem probes_nonempty {H : ℕ} (hH : 0 < H) : (probes H).Nonempty :=
  ⟨{(0,2)}, by simp [probes,window,D,hH]⟩

theorem probes_card (H : ℕ) : #(probes H) = 2^(3*H)-1 := by
  rw [probes,card_erase_of_mem (mem_powerset.mpr (empty_subset _)),card_powerset,width]

theorem work_pos {H : ℕ} (hH : 0<H) (k : ℕ) : 0 < workFactor H k := by
  have := card_pos.mpr (probes_nonempty hH)
  unfold workFactor
  positivity

theorem energy_pos (S : Finset ℕ) (h a : ℕ → ℝ) (H k : ℕ) :
    0 ≤ energy S h a H k :=
  sum_nonneg fun _ _ => tree_nonneg (box_blocks _ _) k 0

theorem in_fibre {H T n : ℕ} {J : Finset Label} (hJ : J ∈ probes H) (hn : n < T)
    (S : Finset ℕ) : #(fibre T S J (cls S (value J n))) ≤ mult H T S := by
  refine le_trans (Finset.le_sup
    (f:=fun i => #(fibre T S J (cls S (value J i)))) (mem_range.mpr hn)) ?_
  exact Finset.le_sup (f:=fun K => (range T).sup fun i =>
    #(fibre T S K (cls S (value K i)))) hJ

theorem row_charge {H T t d n : ℕ} {J : Finset Label} (hJ : J ∈ probes H)
    (S : Finset ℕ) (h : ℕ → ℝ) {a : ℕ → ℝ} (ha : Binary a)
    (ht : t+d ≤ T) (hn : n < T) :
    ∑ m ∈ Ico t (t+d), gram S h a H J n m ≤ (mult H T S:ℝ) := by
  let B := fibre T S J (cls S (value J n))
  calc
    _ ≤ ∑ m ∈ Ico t (t+d), if m ∈ B then (1:ℝ) else 0 := by
      refine sum_le_sum fun m hm => ?_
      unfold gram blocks
      split_ifs with e g g
      · unfold row
        rcases sign_binary ha (value J n) with hn'|hn' <;>
          rcases sign_binary ha (value J m) with hm'|hm' <;> norm_num [hn',hm']
      · exact (g (mem_filter.mpr ⟨mem_range.mpr ((mem_Ico.mp hm).2.trans_le ht),
          (Prod.mk.inj e).2.symm⟩)).elim
      · norm_num
      · exact le_rfl
    _ ≤ _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul,mul_one]
      exact Nat.cast_le.mpr ((card_le_card (show (Ico t (t+d)).filter (· ∈ B) ⊆ B from
        fun _ hu => (mem_filter.mp hu).2)).trans (in_fibre hJ hn S))

theorem block_charge {H T t d : ℕ} {J : Finset Label} (hJ : J ∈ probes H)
    (S : Finset ℕ) (h : ℕ → ℝ) {a : ℕ → ℝ} (ha : Binary a) (ht : t+d ≤ T) :
    box (gram S h a H J) t d ≤ d*(mult H T S:ℝ) := by
  calc
    _ ≤ ∑ _ ∈ Ico t (t+d), (mult H T S:ℝ) :=
      sum_le_sum fun _ hn => row_charge hJ S h ha ht ((mem_Ico.mp hn).2.trans_le ht)
    _ = _ := by simp

/-- The normalization from Lemma 7.1 works on every prescribed set. -/
theorem normalized (S : Finset ℕ) (h : ℕ → ℝ) {a : ℕ → ℝ} (ha : Binary a) (H k : ℕ) :
    energy S h a H k ≤ workFactor H k * mult H (2^k) S := by
  calc
    _ ≤ ∑ _ ∈ probes H, (k+1:ℝ)*2^k*mult H (2^k) S := by
      exact sum_le_sum fun _ hJ => tree_bound
        (fun _ _ ht => block_charge hJ S h ha ht) k 0 (by simp)
    _ = _ := by rw [sum_const,nsmul_eq_mul,workFactor]; ring

end
end TraceCorrelations
end
