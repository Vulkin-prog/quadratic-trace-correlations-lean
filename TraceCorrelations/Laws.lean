module

public import TraceCorrelations.Walsh

/-! # Empirical laws, diagonal coupling and the change of variables -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace TraceCorrelations
public section


theorem xor_mem {U V : Finset Label} {i : Label} :
    i ∈ xorWord U V ↔ (i∈U ∧ i∉V) ∨ (i∈V ∧ i∉U) := by simp [xorWord]

theorem xor_cancel (U V : Finset Label) : xorWord U (xorWord U V) = V := by
  ext i
  simp only [xor_mem]
  tauto

theorem xor_comm (U V : Finset Label) : xorWord U V = xorWord V U := union_comm _ _

theorem xor_closed {H : ℕ} {U V : Finset Label} (hu : U ∈ cube H) (hv : V ∈ cube H) :
    xorWord U V ∈ cube H := by
  refine mem_powerset.mpr fun i hi => ?_
  rcases xor_mem.mp hi with h|h
  · exact mem_powerset.mp hu h.1
  · exact mem_powerset.mp hv h.1

theorem xor_sum {H : ℕ} {U : Finset Label} (hu : U ∈ cube H) (g : Finset Label → ℝ) :
    (∑ V ∈ cube H, g (xorWord U V)) = ∑ V ∈ cube H, g V :=
  sum_bij' (fun V _ => xorWord U V) (fun V _ => xorWord U V)
    (fun _ hv => xor_closed hu hv) (fun _ hv => xor_closed hu hv)
    (fun V _ => xor_cancel U V) (fun V _ => xor_cancel U V) (fun _ _ => rfl)

theorem word_mul {f h : ℕ → ℝ} (hf : Source f) (hh : Source h) (H n : ℕ) :
    word H (fun m => h m*f m) n = xorWord (word H f n) (word H h n) := by
  apply Finset.ext
  intro i
  by_cases hi : i ∈ window H
  · have ho := (obs_ok (win.mp hi).2 n).1
    rcases hf.1 _ ho with a|a <;> rcases hh.1 _ ho with b|b <;>
      norm_num [xor_mem,word,hi,a,b]
  · simp [xor_mem,word,hi]

theorem law_recode {f h : ℕ → ℝ} (hf : Source f) (hh : Source h) (H N : ℕ)
    (U V : Finset Label) :
    joint H N f (fun m => h m*f m) U (xorWord U V) = joint H N f h U V := by
  unfold joint
  refine congrArg (· / (N:ℝ)) (sum_congr rfl fun n _ => ?_)
  rw [word_mul hf hh]
  by_cases e : word H f n = U
  · have he : Function.Injective (xorWord U) := Function.LeftInverse.injective (xor_cancel U)
    simp [e,he.eq_iff]
  · simp [e]

theorem error_recode {f h : ℕ → ℝ} (hf : Source f) (hh : Source h) (H N : ℕ) :
    errorTV H N f (fun m => h m*f m) h =
      (∑ V ∈ cube H, ∑ U ∈ cube H, |residual H N f h U V|) / 2 := by
  unfold errorTV tv
  conv_rhs => rw [sum_comm]
  refine congrArg (· / (2:ℝ)) (sum_congr rfl fun U hu => ?_)
  rw [← xor_sum hu]
  simp [coupling,xor_cancel,law_recode hf hh,residual]

/-- The law map is an isometry, including signed tables. -/
theorem coupling_isometry (H : ℕ) (ν ρ : Finset Label → ℝ) :
    tv H (coupling H ν) (coupling H ρ) = tvOne H ν ρ := by
  have he (U : Finset Label) (hu : U ∈ cube H) :
      (∑ V ∈ cube H, |coupling H ν U V - coupling H ρ U V|) =
      (∑ V ∈ cube H, |ν V - ρ V|)/size H := by
    simp only [coupling, ← sub_div,abs_div, abs_of_pos (size_pos H)]
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [xor_sum hu (fun V => |ν V - ρ V|)]
  unfold tv tvOne
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,cube_count,mul_div_cancel₀ _ (size_pos H).ne']

end
end TraceCorrelations
end
