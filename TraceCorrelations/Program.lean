module

public import TraceCorrelations.Rational

/-! # Exact oracle correctness, including the query cutoff -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace TraceCorrelations
public section


theorem padded_binary (S : Finset ℕ) (a : ℕ → Bool) : Binary (liftQ (padded S a)) := by
  intro p
  unfold liftQ padded
  split_ifs <;> norm_num

theorem peek_binary (B : ℕ) (b : ℕ → Bool) : Binary (liftQ (peek B b)) := by
  intro p
  unfold liftQ peek
  split_ifs <;> norm_num

/-- Both executable answers, read as real numbers, are the selected signs.
It suffices that the oracle is correct at primes up to the explicit bound. -/
theorem execute_correct (fast : Bool) (S : Finset ℕ) (a b : ℕ → Bool)
    {p : ℕ} (hp : Nat.Prime p) {h : ℕ → ℝ} (hh : Source h)
    (hb : ∀ q ≤ query fast p, Nat.Prime q → h q = if b q then -1 else 1) :
    ((execute fast S a b p).1 : ℝ) = F fast S (liftQ (padded S a)) h p ∧
    ((execute fast S a b p).2 : ℝ) = G fast S (liftQ (padded S a)) h p := by
  let u := qSign (peek (query fast p) b)
  have hs : Source (liftQ u) := by
    dsimp only [u]
    rw [cast_sign]
    exact sign_source (peek_binary _ _)
  have e : agree (query fast p) (liftQ u) h := by
    intro q hq hpr
    dsimp only [u]
    rw [cast_sign,sign_prime _ hpr,hb q hq hpr]
    cases g : b q <;> simp [liftQ,peek,hq,hpr,g]
  obtain ⟨hf,hg⟩ := finite_use hs hh e S (liftQ (padded S a))
  rw [← hf p le_rfl hp,← hg p le_rfl hp,G,F,sign_prime _ hp,chosen,← cast_table]
  change ((qTable fast S (padded S a) u (p+1) p:ℚ):ℝ) = _ ∧
    ((u p * qTable fast S (padded S a) u (p+1) p:ℚ):ℝ) = _
  exact ⟨rfl,Rat.cast_mul _ _⟩

/-- First query in the delayed schedule. -/
theorem first_use : query true 2 = 11 := by decide

/-- The next batch on the delayed schedule runs up to k = 7. -/
theorem second_use : query true 3 = 17426 := by decide

end
end TraceCorrelations
end
