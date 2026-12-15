module

public import TraceCorrelations.Laws
public import TraceCorrelations.Realized

/-! # Parseval in each input word and the uniform discrepancy bound -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace TraceCorrelations
public section


theorem expand_atom {H : ℕ} {a : ℕ → ℝ} (ha : Binary a) (h : ℕ → ℝ)
    {U : Finset Label} (hu : U ∈ cube H) (V : Finset Label) (n : ℕ) :
    (∑ J ∈ probes H, walsh U J * (if word H h n = V then row J a n else 0)) =
      size H * (if word H (signAt a) n = U ∧ word H h n = V then (1:ℝ) else 0) -
        (if word H h n = V then 1 else 0) := by
  by_cases e : word H h n = V
  · simp only [e,↓reduceIte,and_true]
    have hw : word H (signAt a) n ∈ cube H := word_ok _ _ _
    calc
      _ = ∑ J ∈ probes H, walsh U J * walsh (word H (signAt a) n) J := by
        exact sum_congr rfl fun _ hj => congrArg (walsh U _ * ·)
          (tests (mem_powerset.mp (mem_erase.mp hj).2) (sign_source ha) n).symm
      _ = _ := by rw [walsh_delta hu hw]; by_cases he : word H (signAt a) n = U <;> simp [he,Ne.symm]
  · simp [e]

theorem expand_residual {H N : ℕ} (hN : 0<N) {a : ℕ → ℝ} (ha : Binary a) (h : ℕ → ℝ)
    {U : Finset Label} (hu : U ∈ cube H) (V : Finset Label) :
    (∑ J ∈ probes H, walsh U J * sample H N a h V J) =
      size H*N*residual H N (signAt a) h U V := by
  simp only [sample,mul_sum]
  rw [sum_comm,sum_congr rfl (fun n _ => expand_atom ha h hu V n),sum_sub_distrib,← mul_sum]
  unfold residual joint empirical
  have := size_pos H
  field_simp

theorem one_column {H N : ℕ} (hN : 0<N) {a : ℕ → ℝ} (ha : Binary a)
    (h : ℕ → ℝ) (V : Finset Label) :
    ((N:ℝ)*∑ U ∈ cube H, |residual H N (signAt a) h U V|)^2 ≤
      ∑ J ∈ probes H, (sample H N a h V J)^2 := by
  have hW := size_pos H
  have u := cs_cube H (fun U => ∑ J ∈ probes H, walsh U J * sample H N a h V J)
  rw [parseval] at u
  have he : (∑ U ∈ cube H, |∑ J ∈ probes H, walsh U J * sample H N a h V J|) =
      size H*N * ∑ U ∈ cube H, |residual H N (signAt a) h U V| := by
    rw [mul_sum]
    exact sum_congr rfl fun U hu => by
      rw [expand_residual hN ha h hu, abs_mul, abs_of_pos (by positivity : 0 < size H * N)]
  rw [he,mul_assoc, mul_pow (size H), ← mul_assoc,← sq] at u
  exact le_of_mul_le_mul_left u (by positivity)

theorem sample_total {H N k : ℕ} (hN : N ≤ 2^k) (h a : ℕ → ℝ) :
    (∑ V ∈ cube H, ∑ J ∈ probes H, (sample H N a h V J)^2) ≤ (k+1:ℝ)*actual h a H k := by
  rw [sum_comm,actual,mul_sum]
  refine sum_le_sum fun J _ => ?_
  refine le_trans ?_ (dyadic_classes (C:=word H h) (A:=cube H) (word_ok H h) (row J a) hN)
  refine le_of_eq (sum_congr rfl fun V _ => congrArg (· ^ 2) (sum_congr rfl fun n _ => ?_))
  by_cases e : word H h n = V <;> simp [e]

/-- Coupling estimate with only one factor of the word count instead of a
separate loss per nonempty character. -/
theorem discrepancy {H N k : ℕ} (hN : 0<N) (ht : N ≤ 2^k) {a h : ℕ → ℝ}
    (ha : Binary a) (hh : Source h) :
    (2*N*errorTV H N (signAt a) (fun n => h n*signAt a n) h)^2 ≤
      size H * ((k+1:ℝ)*actual h a H k) := by
  let q := fun V => (N:ℝ)*∑ U ∈ cube H, |residual H N (signAt a) h U V|
  have hq (V : Finset Label) : 0 ≤ q V := mul_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _)
  have e : 2*N*errorTV H N (signAt a) (fun n => h n*signAt a n) h = ∑ V ∈ cube H, |q V| := by
    rw [error_recode (sign_source ha) hh,sum_congr rfl (fun v _ => abs_of_nonneg (hq v))]
    unfold q
    rw [← mul_sum]
    ring
  rw [e]
  exact (cs_cube H q).trans (mul_le_mul_of_nonneg_left
    ((sum_le_sum fun V _ => one_column hN ha h V).trans (sample_total ht h a)) (size_pos H).le)

end
end TraceCorrelations
end
