module

public import TraceCorrelations.Model

/-! # Dyadic energy as a positive linear functional of a pair kernel -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace TraceCorrelations
public section


theorem tree_succ (G : ℕ → ℕ → ℝ) (k t : ℕ) :
    tree G (k+1) t = box G t (2^(k+1)) + tree G k t + tree G k (t+2^k) := rfl

theorem tree_bound {G : ℕ → ℕ → ℝ} {B : ℝ} {T : ℕ}
    (h : ∀ t d, t+d ≤ T → box G t d ≤ d*B) (k t : ℕ) (ht : t+2^k ≤ T) :
    tree G k t ≤ (k+1:ℝ)*2^k*B := by
  induction k generalizing t with
  | zero =>
    simpa [tree] using h t 1 (by simpa using ht)
  | succ k ih =>
    have hw := h t _ ht
    rw [tree_succ, Nat.cast_succ, pow_succ]
    push_cast at hw
    simp only [pow_succ] at hw ht ⊢
    linarith [ih t (by omega),ih (t+2^k) (by omega)]

theorem tree_nonneg {G : ℕ → ℕ → ℝ} (h : ∀ t d, 0 ≤ box G t d) (k t : ℕ) :
    0 ≤ tree G k t := by
  induction k generalizing t with
  | zero => exact h t 1
  | succ k ih => rw [tree_succ]; exact add_nonneg (add_nonneg (h _ _) (ih _)) (ih _)

theorem tree_congr {G F : ℕ → ℕ → ℝ} {T : ℕ}
    (h : ∀ n < T, ∀ m < T, G n m = F n m) {k t : ℕ} (ht : t+2^k ≤ T) :
    tree G k t = tree F k t := by
  have hw (q d : ℕ) (hu : q+d ≤ T) : box G q d = box F q d :=
    sum_congr rfl fun n hn => sum_congr rfl fun m hm =>
      h n ((mem_Ico.mp hn).2.trans_le hu) m ((mem_Ico.mp hm).2.trans_le hu)
  induction k generalizing t with
  | zero => exact hw t 1 ht
  | succ k ih =>
    have he := hw _ _ ht
    rw [pow_succ] at ht
    rw [tree_succ, tree_succ, he, ih (t:=t) (by omega), ih (t:=t+2^k) (by omega)]

theorem tree_pair {G F L : ℕ → ℕ → ℝ} (h : ∀ n m, G n m + F n m = 2 * L n m)
    (k t : ℕ) : tree G k t + tree F k t = 2 * tree L k t := by
  have he (t d : ℕ) : box G t d + box F t d = 2*box L t d := by
    simp only [box, ← sum_add_distrib, h, mul_sum]
  induction k generalizing t with
  | zero => exact he _ _
  | succ k ih =>
    rw [tree_succ, tree_succ, tree_succ]
    linarith [he t (2^(k+1)),ih t,ih (t+2^k)]

theorem box_sum {α : Type} (A : Finset α) (G : α → ℕ → ℕ → ℝ) (t d : ℕ) :
    box (fun n m => ∑ a ∈ A, G a n m) t d = ∑ a ∈ A, box (G a) t d := by
  unfold box
  rw [sum_comm (s:=A)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem tree_sum {α : Type} (A : Finset α) (G : α → ℕ → ℕ → ℝ) (k t : ℕ) :
    tree (fun n m => ∑ a ∈ A, G a n m) k t = ∑ a ∈ A, tree (G a) k t := by
  induction k generalizing t with
  | zero => exact box_sum A G t 1
  | succ k ih => simp only [tree_succ, box_sum, ih, sum_add_distrib]

theorem box_tensor (u : ℕ → ℝ) (t d : ℕ) :
    box (tensor u) t d = (∑ n ∈ Ico t (t+d), u n)^2 := by
  simp only [box,tensor, sq,sum_mul,mul_sum]
  exact sum_comm

theorem tree_tensor (u : ℕ → ℝ) (k t : ℕ) :
    0 ≤ tree (tensor u) k t :=
  tree_nonneg (fun _ _ => by rw [box_tensor]; exact sq_nonneg _) k t

theorem blocks_expand {α : Type} {C : ℕ → α} {A : Finset α} {n m : ℕ}
    (u : ℕ → ℝ) (h : C n ∈ A) :
    blocks C u n m =
    ∑ a ∈ A, tensor (fun i => if C i = a then u i else 0) n m := by
  rw [sum_eq_single_of_mem (C n) h]
  · simp [tensor,blocks,eq_comm]
  · intro b _ hb
    simp [tensor,Ne.symm hb]

theorem box_blocks {α : Type} (C : ℕ → α) (u : ℕ → ℝ) (t d : ℕ) :
    0 ≤ box (blocks C u) t d := by
  let A := (Ico t (t+d)).image C
  let G := fun a => tensor (fun i => if C i = a then u i else 0)
  have e : box (blocks C u) t d = box (fun n m => ∑ a ∈ A, G a n m) t d :=
    sum_congr rfl fun n hn => sum_congr rfl fun _ _ => blocks_expand u (mem_image_of_mem C hn)
  rw [e,box_sum]
  exact sum_nonneg fun a _ => by unfold G; rw [box_tensor]; exact sq_nonneg _

end
end TraceCorrelations
end
