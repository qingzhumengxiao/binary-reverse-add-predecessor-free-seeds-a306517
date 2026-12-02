import InfiniteSeeds

/-! Numeric version of the eventual interpretation used in PR 172361.
The functions revAux, reverseBinary, iterateRA, reaches, grew, fourPhases and member
below reproduce the original proposal with its word type and evaluator inherited
from Counterexample.lean. This independent project contains no unresolved declarations.
-/
namespace A306517.Literal

private theorem reverse_induction {P : Word → Prop} (w : Word) (base : P [])
    (step : ∀ l b, P l → P (l ++ [b])) : P w := by
  have aux (q : Word) : P q.reverse := by
    induction q with
    | nil => exact base
    | cons a q ih => simpa using step q.reverse a ih
  simpa using aux w.reverse
def revAux : Nat → Nat → Nat → Nat
  | 0, _, a => a
  | k+1, n, a => revAux k (n/2) (2*a+n%2)

def reverseBinary (n : Nat) : Nat :=
  revAux (if n = 0 then 0 else n.log2+1) n 0

def iterateRA (n : Nat) : Nat → Nat
  | 0 => n
  | k+1 => let u := iterateRA n k; u + reverseBinary u

def reaches (m n : Nat) : Prop :=
  ∃ k : Nat, iterateRA m k = n ∧
    ∀ i : Fin k, iterateRA m i.val ≠ reverseBinary (iterateRA m i.val)

def grew (p : Word) (b : Bool) (j : Nat) (core s : Word) : Word :=
  p ++ List.replicate j b ++ core ++ List.replicate j (!b) ++ s

def fourPhases (n : Nat) : Prop :=
  (∀ i, iterateRA n i ≠ reverseBinary (iterateRA n i)) ∧
  ∃ t : Nat, ∃ a b c d : Word, ∀ j : Nat,
    iterateRA n (t+4*j) =
      value (grew [true,false] true j a [false,false]) ∧
    iterateRA n (t+4*j+1) =
      value (grew [true,true] false j b [false,true]) ∧
    iterateRA n (t+4*j+2) =
      value (grew [true,false] true j c [false,false,false]) ∧
    iterateRA n (t+4*j+3) =
      value (grew [true,true] false j d [true,false,true])

def member (w : Word) : Prop :=
  (∃ v : Word, w = [true,false] ++ v ++ [false,false]) ∧
  fourPhases (value w) ∧
  ¬ ∃ m, 0 < m ∧ m < value w ∧ reaches m (value w)

theorem reverse_acc (w : Word) (a : Nat) :
    revAux w.length (value w) a = a*2^w.length + value w.reverse := by
  induction w using reverse_induction generalizing a with
  | base => simp [revAux, value]
  | step w b ih =>
    have hv : value (w++[b]) = value w * 2 + (if b then 1 else 0) := by
      simp [value_append, value]
    have hd : value (w++[b]) / 2 = value w := by rw [hv]; cases b <;> simp; omega
    have hm : value (w++[b]) % 2 = (if b then 1 else 0) := by rw [hv]; cases b <;> simp
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
    rw [revAux, hd, hm, ih]
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,
      value,Nat.pow_succ,List.length_reverse,Nat.add_mul]
    ac_rfl

theorem reverse_value (w : Word) (hc : canonical w) :
    reverseBinary (value w) = value w.reverse := by
  obtain ⟨v,rfl⟩ : ∃ v, w = true::v := by
    cases w with
    | nil => contradiction
    | cons b v => cases b <;> simp_all [canonical]
  have hl : 2^v.length ≤ value (true::v) := by simp [value]
  have hu := value_bound (true::v)
  have hn : value (true::v) ≠ 0 := by have := Nat.two_pow_pos v.length; omega
  have hlog := (Nat.log2_eq_iff hn).mpr (And.intro hl hu)
  simpa only [reverseBinary, if_neg hn, hlog, List.length_cons, Nat.zero_mul, Nat.zero_add] using reverse_acc (true::v) 0


namespace Dynamics
open A306517.Orbit
theorem step_iter {n i : Nat} {u v : Word} (hi : iterateRA n i = value u) (s : Step u v) :
    iterateRA n (i+1) = value v := by
  rw [iterateRA, hi, reverse_value _ s.1, ← s.2.2]

theorem phase_values (m j : Nat) :
    iterateRA (value (candidate m)) (4*j) = value (a m j) ∧
    iterateRA (value (candidate m)) (4*j+1) = value (b m j) ∧
    iterateRA (value (candidate m)) (4*j+2) = value (c m j) ∧
    iterateRA (value (candidate m)) (4*j+3) = value (d m j) := by
  have hA (q : Nat) : iterateRA (value (candidate m)) (4*q) = value (a m q) := by
    induction q with
    | zero => exact congrArg value (starting_word m)
    | succ q ih =>
      obtain ⟨s₁,s₂,s₃,s₄⟩ := four_phases m q
      exact step_iter (step_iter (step_iter (step_iter ih s₁) s₂) s₃) s₄
  obtain ⟨s₁,s₂,s₃,_⟩ := four_phases m j
  have hB := step_iter (hA j) s₁
  have hC := step_iter hB s₂
  exact ⟨hA j,hB,hC,step_iter hC s₃⟩

theorem iterate_on_track (m i : Nat) :
    ∃ w : Word, OnTrack m w ∧ canonical w ∧ iterateRA (value (candidate m)) i = value w := by
  let j := i/4
  obtain ⟨ha,hb,hc,hd⟩ := phase_values m j
  have h : i=4*j ∨ i=4*j+1 ∨ i=4*j+2 ∨ i=4*j+3 := by dsimp [j]; omega
  rcases h with h|h|h|h <;> rw [h]
  · exact ⟨_,Or.inl ⟨j,Or.inl rfl⟩,rfl,ha⟩
  · exact ⟨_,Or.inr ⟨j,Or.inl rfl⟩,rfl,hb⟩
  · exact ⟨_,Or.inl ⟨j,Or.inr rfl⟩,rfl,hc⟩
  · exact ⟨_,Or.inr ⟨j,Or.inr rfl⟩,rfl,hd⟩

theorem numeric_disjoint {m n : Nat} (hne : m≠n) (i j : Nat) :
    iterateRA (value (candidate m)) i ≠ iterateRA (value (candidate n)) j := by
  obtain ⟨w,hw,hc,he⟩ := iterate_on_track m i
  obtain ⟨v,hv,hd,hf⟩ := iterate_on_track n j
  rw [he,hf]
  intro eq
  exact tracks_disjoint hne hw (canonical_unique hc hd eq ▸ hv)

theorem numeric_nonpalindromic (m i : Nat) :
    iterateRA (value (candidate m)) i ≠ reverseBinary (iterateRA (value (candidate m)) i) := by
  obtain ⟨w,hw,hc,he⟩ := iterate_on_track m i
  have hn : w.reverse ≠ w := by
    rcases hw with ⟨j,rfl|rfl⟩ | ⟨j,rfl|rfl⟩
    · exact (all_nonpalindromic m j).1
    · exact (all_nonpalindromic m j).2.2.1
    · exact (all_nonpalindromic m j).2.1
    · exact (all_nonpalindromic m j).2.2.2
  rw [he,reverse_value _ hc]
  exact fun eq ↦ hn (value_injective_fixed (List.length_reverse (as:=w)) eq.symm)

private theorem singleton_copies (v : Bool) (j : Nat) : copies [v] j = List.replicate j v := by
  induction j with
  | zero => rfl
  | succ j ih => simp [copies,ih,List.replicate_succ]

private theorem grow_shift (p core s : Word) (v : Bool) (j : Nat) :
    p ++ List.replicate (j+1) v ++ core ++ List.replicate (j+1) (!v) ++ s =
    grew p v j ([v]++core++[!v]) s := by
  rw [List.replicate_succ' (a:=v),List.replicate_succ (a:=!v)]
  simp [grew,List.append_assoc]

private theorem grow_shift_suffix (p core s : Word) (v : Bool) (j : Nat) :
    p ++ List.replicate (j+1) v ++ core ++ List.replicate (j+1) (!v) ++ s =
    grew p v j ([v]++core) ([!v]++s) := by
  rw [List.replicate_succ' (a:=v),List.replicate_succ' (a:=!v)]
  simp [grew,List.append_assoc]

/-- All grammar words satisfy the official four-phase predicate. -/
theorem actual_four_phases (m : Nat) : fourPhases (value (candidate m)) := by
  refine ⟨numeric_nonpalindromic m,4,
    [true] ++ (copies [true,false,true,false,false,true,false] m ++ [true,false,true]) ++ [false],
    [false] ++ (copies [false,true,false,false,true,true,true] m ++ [false,true,false]) ++ [true],
    [true] ++ (copies [true,true,false,true,false,true,false] m ++ [true,true,false,true]),
    [false] ++ (copies [true,false,false,false,true,false,true] m ++ [true,false,false,false]),?_⟩
  intro j
  have ⟨ha,hb,hc,hd⟩ := phase_values m (j+1)
  rw [show 4*(j+1)=4+4*j by omega] at ha hb hc hd
  rw [ha,hb,hc,hd]
  refine ⟨congrArg value ?_,congrArg value ?_,congrArg value ?_,congrArg value ?_⟩
  · simp only [a, singleton_copies]
    simpa [List.append_assoc] using (grow_shift [true,false]
      (copies [true,false,true,false,false,true,false] m ++ [true,false,true]) [false,false] true j)
  · simp only [b, singleton_copies]
    simpa [List.append_assoc] using (grow_shift [true,true]
      (copies [false,true,false,false,true,true,true] m ++ [false,true,false]) [false,true] false j)
  · simp only [c, singleton_copies]
    simpa [List.append_assoc] using (grow_shift_suffix [true,false]
      (copies [true,true,false,true,false,true,false] m ++ [true,true,false,true]) [false,false] true j)
  · simp only [d, singleton_copies]
    simpa [List.append_assoc] using (grow_shift_suffix [true,true]
      (copies [true,false,false,false,true,false,true] m ++ [true,false,false,false]) [false,true] false j)


end Dynamics
open A306517.Seeds

/-- Every positive natural number has a canonical finite binary word. -/
theorem positive_word (n : Nat) (hn : 0<n) : ∃ w : Word, canonical w ∧ value w = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 1
    · subst n; exact ⟨[true],rfl,rfl⟩
    · have small : n/2 < n := by omega
      have pos : 0<n/2 := by omega
      obtain ⟨w,c,e⟩ := ih _ small pos
      let b := decide (n%2=1)
      refine ⟨w++[b],?_,?_⟩
      · cases w <;> simp_all [canonical]
      · rw [value_append,e]
        by_cases rem : n%2=1 <;> simp [b,rem,value] <;> omega

private theorem iterate_add (n i j : Nat) :
    iterateRA n (i+j) = iterateRA (iterateRA n i) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (fun x => x + reverseBinary x) ih

private theorem iterate_positive {m : Nat} (hm : 0 < m) (i : Nat) : 0 < iterateRA m i := by
  induction i with
  | zero => exact hm
  | succ i ih => simp only [iterateRA]; omega

private theorem seed_canonical (k : Nat) : canonical (seed k) :=
  (seed_steps k).1.1

theorem ordinary_minimal (k : Nat) :
    ¬ ∃ m : Nat, 0 < m ∧ m < value (seed k) ∧ reaches m (value (seed k)) := by
  rintro ⟨m,hpos,lower,i,eq,_⟩
  cases i with
  | zero => simp [iterateRA] at eq; omega
  | succ i =>
    obtain ⟨u,hu,eu⟩ := positive_word (iterateRA m i) (iterate_positive hpos i)
    apply seed_no_predecessor k
    refine ⟨u,hu,seed_canonical k,?_⟩
    rw [← reverse_value _ hu,eu]
    exact eq.symm

private theorem step4 (k : Nat) :
    iterateRA (value (seed k)) 4 = value (candidate (2*k+1)) := by
  obtain ⟨s0,s1,s2,s3⟩ := seed_steps k
  exact Dynamics.step_iter (Dynamics.step_iter (Dynamics.step_iter
    (Dynamics.step_iter (i:=0) rfl s0) s1) s2) s3

private theorem numerical_nonpal {w : Word} (hc : canonical w) (h : w.reverse ≠ w) :
    value w ≠ reverseBinary (value w) := by
  rw [reverse_value w hc]
  exact fun he => h (value_injective_fixed (List.length_reverse (as:=w)) he.symm)

theorem primitive_four_phases (k : Nat) : fourPhases (value (seed k)) := by
  obtain ⟨tail,lead,a,b,c,d,patterns⟩ := Dynamics.actual_four_phases (2*k+1)
  have jump (j : Nat) : iterateRA (value (seed k)) (4+j) = iterateRA (value (candidate (2*k+1))) j := by
    rw [iterate_add,step4]
  constructor
  · intro i
    by_cases hi : 4 ≤ i
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [jump]; exact tail _
    · obtain ⟨s0,s1,s2,_⟩ := seed_steps k
      have b0 := Dynamics.step_iter (i:=0) rfl s0
      have b1 := Dynamics.step_iter b0 s1
      have b2 := Dynamics.step_iter b1 s2
      have nt {v : Word} (h : v=seed k ∨ Walk (seed k) v) (hc : canonical v) :
          value v ≠ reverseBinary (value v) := numerical_nonpal hc (seed_orbit_avoids_palindromes k h)
      have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
      rcases e with rfl|rfl|rfl|rfl
      · exact nt (Or.inl rfl) s0.1
      · rw [b0]; exact nt (Or.inr (.single s0)) s0.2.1
      · rw [b1]; exact nt (Or.inr (.next (.single s0) s1)) s1.2.1
      · rw [b2]; exact nt (Or.inr (.next (.next (.single s0) s1) s2)) s2.2.1
  · refine ⟨4+lead,a,b,c,d,?_⟩
    intro j
    simpa only [Nat.add_assoc,jump] using patterns j

theorem explicit_literal_members (k : Nat) : member (seed k) :=
  ⟨seed_shape k,primitive_four_phases k,ordinary_minimal k⟩

theorem arbitrarily_large_literal_members (bound : Nat) :
    ∃ w : Word, bound < value w ∧ member w := by
  refine ⟨seed bound,?_,explicit_literal_members bound⟩
  change bound < value (tiled w0 bound)
  rw [tiled,spaced_value]
  change bound < 1144 * geom 16384 bound
  have g (k : Nat) : k < geom 16384 k := by
    induction k with
    | zero => decide
    | succ k ih => simp only [geom]; omega
  have := g bound
  omega

#print axioms arbitrarily_large_literal_members

end A306517.Literal
