module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination

/-!
# Continuous normal factors on three quadratic traces

The definitions are repeated in the independent statement file. This module
keeps the import order and compiler-generated proof names consistent.
-/

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace TraceCorrelations
@[expose] public section

/-- Shift and discriminand. Origins 0 through T−1 encode 2 through T+1. -/
abbrev Label := ℕ × ℤ

/-- The three discriminands. -/
def D : Finset ℤ := {-1,-2,2}

/-- Window of distinct labels. -/
def window (H : ℕ) := range H ×ˢ D

/-- Shifted argument of a quadratic. -/
def point (i : Label) (n : ℕ) := n+2+i.1

/-- Observation before applying a sign. -/
def obs (n : ℕ) (i : Label) := (((point i n : ℕ) : ℤ)^2-i.2).toNat

/-- Product over a nonempty Walsh test (also defined for the empty set). -/
def value (J : Finset Label) (n : ℕ) := ∏ i ∈ J, obs n i

/-- The odd-valuation mask, including the prescribed primes. -/
def mask (m : ℕ) := m.primeFactors.filter fun p => Odd (m.factorization p)

/-- Exterior square class, stored as its set of primes. -/
def cls (S : Finset ℕ) (m : ℕ) := mask m \ S

/-- Origins with a common exterior square class. -/
def fibre (T : ℕ) (S : Finset ℕ) (J : Finset Label) (b : Finset ℕ) :=
  (range T).filter fun n => cls S (value J n) = b

/-- Maximum multiplicity with zero returned for empty windows or samples. -/
def mult (H T : ℕ) (S : Finset ℕ) :=
  ((window H).powerset.erase ∅).sup fun J =>
    (range T).sup fun n => #(fibre T S J (cls S (value J n)))

/-- Each label other than the chosen one can contribute an exceptional prime. -/
def elim (i j : Label) : ℤ :=
  (j.2-i.2-((j.1:ℤ)-i.1)^2)^2-4*((j.1:ℤ)-i.1)^2*i.2

/-- A set of allowed prime factors common to all origins in one fibre. -/
def pool (S b : Finset ℕ) (J : Finset Label) (i : Label) :=
  S ∪ b ∪ (J.erase i).biUnion fun j => (elim i j).natAbs.primeFactors

/-- Subsets that can support a small squarefree number. -/
def small (P : Finset ℕ) (X : ℕ) :=
  (P.erase 0).powerset.filter fun A => (∏ p ∈ A, p) ≤ X

/-- Three-shift elimination polynomial in the gaps. -/
def triple (a b d e f : ℤ) := a*b*(a+b)+(a+b)*e-b*d-a*f

/-- Vanishing labels at a residue. The representative can be negative. -/
def zeros (q H : ℕ) (x : ℤ) :=
  (window H).filter fun i => (q:ℤ) ∣ (x+i.1)^2-i.2

/-- Sum over both copies of an interval. -/
def box (G : ℕ → ℕ → ℝ) (t d : ℕ) :=
  ∑ n ∈ Ico t (t+d), ∑ m ∈ Ico t (t+d), G n m

/-- Sum of the box functionals on the full dyadic tree, leaves included. -/
def tree (G : ℕ → ℕ → ℝ) (k : ℕ) :=
  Nat.rec (motive:=fun _ => ℕ → ℝ)
    (fun t => box G t 1)
    (fun j f t => box G t (2^(j+1)) + f t + f (t+2^j)) k

/-- Kernel of rank at most one. -/
def tensor (u : ℕ → ℝ) := fun n m : ℕ => u n*u m

/-- A rank-one kernel in each class. -/
def blocks {α : Type} (C : ℕ → α) (u : ℕ → ℝ) :=
  fun n m => if C n = C m then u n*u m else 0

/-- Arrays of prime signs, padded by arbitrary signs at unused indices. -/
def Binary (a : ℕ → ℝ) := ∀ p, a p = 1 ∨ a p = -1

/-- A multiplicative source on the positive integers. The value at zero is unused. -/
def Source (h : ℕ → ℝ) := (∀ m, 0<m → h m = 1 ∨ h m = -1) ∧
  ∀ m n, 0<m → 0<n → h (m*n) = h m * h n

/-- Product over the odd prime factors, in the sense of odd valuation. -/
def signAt (a : ℕ → ℝ) (m : ℕ) := ∏ p ∈ mask m, a p

/-- The set of coordinates bearing a minus sign. -/
def word (H : ℕ) (h : ℕ → ℝ) (n : ℕ) :=
  (window H).filter fun i => h (obs n i) = -1

/-- Negate just one prime sign (ineffective at a nonprime). -/
def flipAt (p : ℕ) (a : ℕ → ℝ) := fun q => if q=p then -a q else a q

/-- Table of signs attached to a pattern. -/
def coord (U : Finset Label) (i : Label) : ℝ := if i ∈ U then -1 else 1

/-- Walsh character indexed by a set of labels. -/
def walsh (U J : Finset Label) := ∏ i ∈ J, coord U i

/-- The target product word associated with a pair of observed words. -/
def xorWord (U V : Finset Label) := U \ V ∪ V \ U

/-- Nontrivial sign characters. -/
def probes (H : ℕ) := (window H).powerset.erase ∅

/-- The signs on a given row of the test. -/
def row (J : Finset Label) (a : ℕ → ℝ) (n : ℕ) := signAt a (value J n)

/-- Condition on the input word and on the remaining monomial. -/
def gram (S : Finset ℕ) (h a : ℕ → ℝ) (H : ℕ) (J : Finset Label) :=
  blocks (fun n => (word H h n, cls S (value J n))) (row J a)

/-- Conditional expectation of the prefix energy, evaluated without summing
over sign extensions. -/
def energy (S : Finset ℕ) (h a : ℕ → ℝ) (H k : ℕ) :=
  ∑ J ∈ probes H, tree (gram S h a H J) k 0

/-- Realized prefix energy for the full sign sequence. -/
def actual (h a : ℕ → ℝ) (H k : ℕ) :=
  ∑ J ∈ probes H, tree (blocks (word H h) (row J a)) k 0

/-- Per-scale normalizing factor before paying for the multiplicity. -/
def workFactor (H k : ℕ) := (#(probes H):ℝ)*(k+1)*2^k

/-- A deterministic order of prime decisions. Composite indices can be skipped. -/
def fixed (S : Finset ℕ) (r : ℕ) := S ∪ range r

/-- A batch opens just before the sign with this index is decided. -/
def opening (fast : Bool) (s : ℕ) := if fast then 4^s-1 else s

/-- In the faster schedule use the actual exterior classes after the delay. -/
def toll (fast : Bool) (S : Finset ℕ) (s H k : ℕ) : ℝ :=
  if fast then (mult H (2^k) (fixed S (opening fast s)):ℝ)
  else 2^s*(mult H (2^k) S:ℝ)

/-- Normalize one test at its batch opening time. -/
def divisor (fast : Bool) (S : Finset ℕ) (s H k : ℕ) : ℝ :=
  (workFactor H k * toll fast S s H k) * (2^H * (4*8^s))

/-- Conditional energy of one batch at a specified depth. -/
def bill (fast : Bool) (S : Finset ℕ) (h a : ℕ → ℝ) (s r : ℕ) :=
  ∑ i ∈ range (4^s), ∑ k ∈ range (2*4^s),
    energy (fixed S r) h a (i+1) k / divisor fast S s (i+1) k

/-- Reserve for a whole batch. -/
def reserve (s : ℕ) : ℝ := 1 / 2^(s+1)

/-- The batch is charged at face value until it opens. -/
def fee (fast : Bool) (S : Finset ℕ) (h a : ℕ → ℝ) (s r : ℕ) :=
  if opening fast s < r then bill fast S h a s r else reserve s

/-- Finite decision criterion, including any as yet unused reserves. -/
def cost (fast : Bool) (S : Finset ℕ) (h a : ℕ → ℝ) (r : ℕ) :=
  ∑ s ∈ range r, fee fast S h a s r

/-- A prescribed coordinate has only one child. -/
def other (S : Finset ℕ) (p : ℕ) (a : ℕ → ℝ) :=
  if p ∈ S then a else flipAt p a

/-- Keep the current padded sign on ties. -/
def decideNext (fast : Bool) (S : Finset ℕ) (h a : ℕ → ℝ) (p : ℕ) :=
  if cost fast S h a (p+1) ≤ cost fast S h (other S p a) (p+1)
  then a else other S p a

/-- The table after resolving indices strictly below the given depth. -/
def table (fast : Bool) (S : Finset ℕ) (ξ h : ℕ → ℝ) (r : ℕ) :=
  Nat.rec (motive:=fun _ => ℕ → ℝ) ξ (fun p a => decideNext fast S h a p) r

/-- Diagonal of the irrevocable decisions. -/
def chosen (fast : Bool) (S : Finset ℕ) (ξ h : ℕ → ℝ) (p : ℕ) :=
  table fast S ξ h (p+1) p

/-- The first factor. -/
def F (fast : Bool) (S : Finset ℕ) (ξ h : ℕ → ℝ) := signAt (chosen fast S ξ h)

/-- The second factor is the pointwise product. -/
def G (fast : Bool) (S : Finset ℕ) (ξ h : ℕ → ℝ) (n : ℕ) := h n * F fast S ξ h n

/-- Admission of a target into a finite batch. -/
def fits (s H k : ℕ) := 0 < H ∧ H ≤ 4^s ∧ k < 2*4^s

/-- First batch containing the requested test, possibly with overshoot in one dimension. -/
def batch (H k : ℕ) := max (Nat.clog 4 H) (Nat.log 4 (2*k+1))

/-- All patterns as subsets of the labels. -/
def cube (H : ℕ) := (window H).powerset

/-- Number of patterns, used as a real normalization. -/
def size (H : ℕ) : ℝ := 2^(3*H)

/-- Empirical word law of a source. -/
def empirical (H N : ℕ) (h : ℕ → ℝ) (V : Finset Label) : ℝ :=
  (∑ n ∈ range N, if word H h n = V then (1:ℝ) else 0) / N

/-- Joint empirical word law. -/
def joint (H N : ℕ) (f g : ℕ → ℝ) (U V : Finset Label) : ℝ :=
  (∑ n ∈ range N, if word H f n = U ∧ word H g n = V then (1:ℝ) else 0) / N

/-- Coupling obtained with an independent uniform mask. -/
def coupling (H : ℕ) (ν : Finset Label → ℝ) (U V : Finset Label) :=
  ν (xorWord U V) / size H

/-- Total variation of two tables on the pair cube. -/
def tv (H : ℕ) (u v : Finset Label → Finset Label → ℝ) :=
  (∑ U ∈ cube H, ∑ V ∈ cube H, |u U V - v U V|) / 2

/-- Total variation of two word laws. -/
def tvOne (H : ℕ) (u v : Finset Label → ℝ) :=
  (∑ U ∈ cube H, |u U - v U|) / 2

/-- The error measured in Theorem 1.3. -/
def errorTV (H N : ℕ) (f g h : ℕ → ℝ) :=
  tv H (joint H N f g) (coupling H (empirical H N h))

/-- The same residual in the coordinates of the first factor and product. -/
def residual (H N : ℕ) (f h : ℕ → ℝ) (U V : Finset Label) :=
  joint H N f h U V - empirical H N h V / size H

/-- Walsh sum over a single input word. -/
def sample (H N : ℕ) (a h : ℕ → ℝ) (V J : Finset Label) :=
  ∑ n ∈ range N, if word H h n = V then row J a n else 0

/-- The prescribed set to which the arithmetic estimate is applied. -/
def chargedSet (fast : Bool) (S : Finset ℕ) (H k : ℕ) :=
  if fast then fixed S (opening fast (batch H k)) else S

/-- Upper endpoint for the horizons used by decision p. -/
def reach (fast : Bool) (p : ℕ) :=
  if fast then 4^Nat.log 4 (p+1) else 4^p

/-- Largest integer that might have to be factored in order to read the
input for decisions up to and including p. -/
def query (fast : Bool) (p : ℕ) :=
  max p ((2^(2*reach fast p-1) + reach fast p)^2+2)

/-- Agreement in a cylinder of prime coordinates. -/
def agree (B : ℕ) (h h' : ℕ → ℝ) := ∀ p ≤ B, Nat.Prime p → h p = h' p

/-- Uniform word frequency at every fixed horizon. -/
def Normal (f : ℕ → ℝ) :=
  ∀ H : ℕ, 0<H → ∀ U ∈ cube H,
    Tendsto (fun N => empirical H N f U) atTop (𝓝 (1/size H))

/-- Finite multiplication of rational prime values. -/
def qSign (a : ℕ → ℚ) (m : ℕ) := ∏ p ∈ mask m, a p

/-- Lift a rational array to the proof model. -/
def liftQ (a : ℕ → ℚ) := fun p => (a p : ℝ)

/-- The rational input pattern. -/
def qWord (H : ℕ) (h : ℕ → ℚ) (n : ℕ) :=
  (window H).filter fun i => h (obs n i) = -1

/-- Compute a conditional kernel entry. -/
def qGram (S : Finset ℕ) (h a : ℕ → ℚ) (H : ℕ) (J : Finset Label) (n m : ℕ) :=
  if (qWord H h n, cls S (value J n)) = (qWord H h m, cls S (value J m))
  then qSign a (value J n) * qSign a (value J m) else 0

/-- Rational sum over a dyadic cell. -/
def qBox (K : ℕ → ℕ → ℚ) (t d : ℕ) :=
  ∑ n ∈ Ico t (t+d), ∑ m ∈ Ico t (t+d), K n m

/-- Rational sum over the full tree of dyadic cells. -/
def qTree (K : ℕ → ℕ → ℚ) (k : ℕ) :=
  Nat.rec (motive:=fun _ => ℕ → ℚ)
    (fun t => qBox K t 1)
    (fun j f t => qBox K t (2^(j+1)) + f t + f (t+2^j)) k

/-- Rational conditional energy. -/
def qEnergy (S : Finset ℕ) (h a : ℕ → ℚ) (H k : ℕ) :=
  ∑ J ∈ probes H, qTree (qGram S h a H J) k 0

/-- Multiplicity charge in exact arithmetic. -/
def qToll (fast : Bool) (S : Finset ℕ) (s H k : ℕ) : ℚ :=
  if fast then (mult H (2^k) (fixed S (opening fast s)):ℚ)
  else 2^s*(mult H (2^k) S:ℚ)

/-- Cost denominator. -/
def qDivisor (fast : Bool) (S : Finset ℕ) (s H k : ℕ) : ℚ :=
  ((#(probes H):ℚ)*(k+1)*2^k * qToll fast S s H k) * (2^H * (4*8^s))

/-- Exact, finite evaluation of the contributions due. -/
def qCost (fast : Bool) (S : Finset ℕ) (h a : ℕ → ℚ) (r : ℕ) :=
  ∑ s ∈ range r, if opening fast s < r then
    ∑ i ∈ range (4^s), ∑ k ∈ range (2*4^s),
      qEnergy (fixed S r) h a (i+1) k / qDivisor fast S s (i+1) k
    else 1 / 2^(s+1)

/-- Alternative sign, respecting the prescription. -/
def qOther (S : Finset ℕ) (p : ℕ) (a : ℕ → ℚ) :=
  if p ∈ S then a else fun i => if i=p then -a i else a i

/-- A finite program, with an exact rational comparison at every step. -/
def qTable (fast : Bool) (S : Finset ℕ) (ξ h : ℕ → ℚ) (r : ℕ) :=
  ((List.range r).foldl (fun st p =>
    let a := st.1
    let b := qOther S p a
    if qCost fast S h a (p+1) ≤ qCost fast S h b (p+1) then (a,()) else (b,()))
    (ξ,())).1

/-- False codes +1, true codes -1. Read only primes within a given bound. -/
def peek (B : ℕ) (b : ℕ → Bool) (p : ℕ) : ℚ :=
  if p ≤ B ∧ Nat.Prime p then (if b p then -1 else 1) else 1

/-- Executable prime query for both factors. The first bit array is the
prescription, padded by +1, and the second is the oracle. -/
def execute (fast : Bool) (S : Finset ℕ) (a b : ℕ → Bool) (p : ℕ) :=
  let ξ : ℕ → ℚ := fun t => if t ∈ S then (if a t then -1 else 1) else 1
  let h := qSign (peek (query fast p) b)
  let y := qTable fast S ξ h (p+1) p
  (y,h p*y)

/-- Rational prescription with a fixed exterior padding. -/
def padded (S : Finset ℕ) (a : ℕ → Bool) (t : ℕ) : ℚ :=
  if t ∈ S then (if a t then -1 else 1) else 1

/-- Average the realized tree over the next r fair keep-or-flip decisions
starting at index p. A prescribed index gives two identical contributions. -/
def fair (S : Finset ℕ) (h : ℕ → ℝ) (H k r : ℕ) :=
  Nat.rec (motive:=fun _ => ℕ → (ℕ → ℝ) → ℝ)
    (fun _ a => actual h a H k)
    (fun _ f p a => (f (p+1) a + f (p+1) (other S p a))/2) r

end
end TraceCorrelations
end
