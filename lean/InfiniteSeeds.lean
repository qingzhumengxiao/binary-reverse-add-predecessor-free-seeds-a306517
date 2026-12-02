import Counterexample

namespace A306517.Seeds

/-- Separate the first and last two digits of a word of length at least four. -/
private theorem outer_split {u : Word} (large : 4 ≤ u.length) :
    ∃ p a m b c, u = [p,a] ++ m ++ [b,c] := by
  cases u with
  | nil => simp at large
  | cons p t =>
    cases t with
    | nil => simp at large
    | cons a r =>
      generalize hr : r.reverse = q
      have hlen : r.length = q.length := by simpa using congrArg List.length hr
      cases q with
      | nil => simp_all
      | cons c q =>
        cases q with
        | nil => simp_all
        | cons b q =>
          refine ⟨p,a,q.reverse,b,c,?_⟩
          have he := congrArg List.reverse hr
          simpa [List.reverse_cons, List.append_assoc] using congrArg (fun l => p :: a :: l) he

/-- An even reverse sum ending in 00 cannot start in 100 (for values at least 32).
The two near-end digits must have opposite signs as bits; the leading pair then
forces the sum across the next dyadic threshold. -/
theorem no_image_100_00 {w : Word} {t : Word} (hprefix : w = [true,false,false] ++ t)
    (suffix : value w % 4 = 0) (large : 32 ≤ value w) :
    ¬ ∃ u, Step u w := by
  rintro ⟨u,hu,_,eq⟩
  have bound := value_bound u
  have bound' := value_bound u.reverse
  rw [List.length_reverse] at bound'
  have long : 4 ≤ u.length := by
    apply Classical.byContradiction
    intro short
    have hp : 2^u.length ≤ 2^3 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨p,a,m,b,c,rfl⟩ := outer_split long
  have hp : p = true := by simpa [canonical] using hu
  subst p
  have rev : ([true,a] ++ m ++ [b,c]).reverse = [c,b] ++ m.reverse ++ [a,true] := by
    simp [List.reverse_append, List.append_assoc]
  rw [rev] at eq
  have hx (p a b c : Bool) (v : Word) :
      value ([p,a] ++ v ++ [b,c]) =
      (4 * value [p,a]) * 2^v.length + 4 * value v + value [b,c] := by
    rw [value_append, value_append]
    simp [Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm,
      Nat.mul_assoc]
  rw [hx, hx, List.length_reverse] at eq
  have vt := value_bound t
  have vm := value_bound m
  have vm' := value_bound m.reverse
  simp only [List.length_reverse] at vm'
  have wp : value w = 4 * 2^t.length + value t := by
    rw [hprefix,value_append]; rfl
  have gap : 2^t.length ≤ 4 * 2^m.length ∨ 8 * 2^m.length ≤ 2^t.length := by
    by_cases h : t.length ≤ m.length+2
    · left
      simpa [Nat.pow_add, Nat.mul_comm] using (Nat.pow_le_pow_right (by decide : 0<2) h)
    · right
      have h' : m.length+3 ≤ t.length := by omega
      simpa [Nat.pow_add, Nat.mul_comm] using (Nat.pow_le_pow_right (by decide : 0<2) h')
  cases a <;> cases b <;> cases c <;> simp [value] at eq <;> omega

def w0 : Word := [true,false,false,false,true,true,true,true,false,false,false]
def w1 : Word := [true,false,true,false,true,true,false,true,false,false,true]
def w2 : Word := [true,false,true,false,false,false,false,true,true,true,true,false]
def w3 : Word := [true,false,false,false,true,true,false,true,false,false,false,true,true]
def w4 : Word := [true,false,true,false,true,false,false,true,false,true,false,true,false,false]

def tiled (w : Word) (k : Nat) : Word := spaced w (14-w.length) k
def seed (k : Nat) := tiled w0 k

private theorem tiled_value (w : Word) (k : Nat) (h : w.length ≤ 14) :
    value (tiled w k) = value w * geom 16384 k := by
  rw [tiled,spaced_value,Nat.sub_add_cancel h]

private theorem tiled_reverse_value (w : Word) (k : Nat) (h : w.length ≤ 14) :
    value (tiled w k).reverse = value w.reverse * geom 16384 k := by
  rw [tiled,spaced_reverse,spaced_value,List.length_reverse,Nat.sub_add_cancel h]

private theorem tiled_step (k : Nat) {u v : Word} (hu : u.length ≤ 14)
    (hv : v.length ≤ 14) (s : Step u v) : Step (tiled u k) (tiled v k) := by
  refine ⟨spaced_canonical _ s.1 _ _, spaced_canonical _ s.2.1 _ _, ?_⟩
  rw [tiled_value _ _ hu, tiled_value _ _ hv, tiled_reverse_value _ _ hu, s.2.2, Nat.add_mul]

private theorem tiled_nonpal (k : Nat) {w : Word} (hw : w.length ≤ 14)
    (hne : value w.reverse ≠ value w) : (tiled w k).reverse ≠ tiled w k := by
  intro hs
  have hv := congrArg value hs
  rw [tiled_reverse_value _ _ hw,tiled_value _ _ hw] at hv
  exact hne (Nat.eq_of_mul_eq_mul_right (geom_pos _ _) hv)

theorem seed_shape (k : Nat) : sameShape (seed k) := by
  induction k with
  | zero => exact ⟨[false,false,true,true,true,true,false], rfl⟩
  | succ k ih =>
    obtain ⟨m,hm⟩ := ih
    let t : Word := [true,false,false,false,true,true,true,true,false]
    have hw : w0 = t ++ [false,false] := rfl
    change sameShape (seed k ++ List.replicate 3 false ++ w0)
    refine ⟨m ++ [false,false] ++ List.replicate 3 false ++ t, ?_⟩
    rw [hm,hw]
    simp [List.append_assoc]

theorem seed_no_predecessor (k : Nat) : ¬ ∃ u, Step u (seed k) := by
  have pref : ∃ t, seed k = [true,false,false] ++ t := by
    cases k with
    | zero => exact ⟨_,rfl⟩
    | succ k =>
      unfold seed tiled
      rw [spaced_left w0 _ k]
      exact ⟨_,rfl⟩
  obtain ⟨t,ht⟩ := pref
  apply no_image_100_00 ht
  · change value (tiled w0 k) % 4 = 0
    rw [tiled_value _ _ (by decide)]
    change (1144 * geom 16384 k) % 4 = 0
    omega
  · change 32 ≤ value (tiled w0 k)
    rw [tiled_value _ _ (by decide)]
    change 32 ≤ 1144 * geom 16384 k
    have := geom_pos 16384 k
    omega

theorem seed_minimal (k : Nat) : ¬ Earlier (seed k) := by
  rintro ⟨u,_,walk⟩
  have last {p q : Word} (w : Walk p q) : ∃ x, Step x q := by
    cases w with
    | single s => exact ⟨_,s⟩
    | next _ s => exact ⟨_,s⟩
  exact seed_no_predecessor _ (last walk)

private theorem tiled_target (k : Nat) : tiled w4 k = candidate (2*k+1) := by
  rw [candidate_spaced]
  induction k with
  | zero => rfl
  | succ k ih =>
    change (spaced w4 0 k ++ [] ++ w4) = _
    rw [List.append_nil]
    rw [show 2*(k+1)+1 = (2*k+1)+1+1 by omega]
    change tiled w4 k ++ w4 = ((spaced block 0 (2*k+1) ++ [] ++ block) ++ [] ++ block)
    rw [ih]
    simp only [List.append_nil, List.append_assoc]
    rfl

theorem seed_steps (k : Nat) :
    Step (seed k) (tiled w1 k) ∧ Step (tiled w1 k) (tiled w2 k) ∧
    Step (tiled w2 k) (tiled w3 k) ∧ Step (tiled w3 k) (candidate (2*k+1)) := by
  rw [← tiled_target]
  refine ⟨tiled_step k (by decide) (by decide) ⟨rfl,rfl,by decide⟩,
    tiled_step k (by decide) (by decide) ⟨rfl,rfl,by decide⟩,
    tiled_step k (by decide) (by decide) ⟨rfl,rfl,by decide⟩,
    tiled_step k (by decide) (by decide) ⟨rfl,rfl,by decide⟩⟩

private def Along (k : Nat) (w : Word) : Prop :=
  w = seed k ∨ w = tiled w1 k ∨ w = tiled w2 k ∨ w = tiled w3 k ∨ Orbit.InOrbit (2*k+1) w

private theorem along_step {k x y} (hx : Along k x) (s : Step x y) : Along k y := by
  obtain ⟨s0,s1,s2,s3⟩ := seed_steps k
  rcases hx with rfl | rfl | rfl | rfl | (rfl | walk)
  · exact Or.inr (Or.inl (successor_unique s s0))
  · exact Or.inr (Or.inr (Or.inl (successor_unique s s1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (successor_unique s s2))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (successor_unique s s3)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (.single s)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (.next walk s)))))

theorem seed_orbit_avoids_palindromes (k : Nat) {w : Word}
    (reach : w = seed k ∨ Walk (seed k) w) : w.reverse ≠ w := by
  have closure {x y : Word} (path : Walk x y) : Along k x → Along k y := by
    induction path with
    | single s => exact fun h => along_step h s
    | next _ s ih => exact fun h => along_step (ih h) s
  have start : Along k (seed k) := Or.inl rfl
  have a : Along k w := reach.elim (fun h => h ▸ start) (fun h => closure h start)
  rcases a with rfl | rfl | rfl | rfl | prev
  · exact tiled_nonpal k (by decide) (by decide)
  · exact tiled_nonpal k (by decide) (by decide)
  · exact tiled_nonpal k (by decide) (by decide)
  · exact tiled_nonpal k (by decide) (by decide)
  · exact Orbit.no_orbit_word_palindromic prev

theorem enters_four_phases (k : Nat) : Walk (seed k) (Orbit.a (2*k+1) 0) := by
  obtain ⟨s0,s1,s2,s3⟩ := seed_steps k
  rw [← Orbit.starting_word]
  exact .next (.next (.next (.single s0) s1) s2) s3

/-- Literal positive-trajectory minimality and eventual four-phase behavior. The phase
words are the explicit four infinite families in the accompanying orbit theorem. -/
def EventualSeed (w : Word) : Prop :=
  sameShape w ∧ ¬ Earlier w ∧ (∀ v : Word, v = w ∨ Walk w v → v.reverse ≠ v) ∧
  ∃ m : Nat, Walk w (Orbit.a m 0) ∧ ∀ j : Nat,
    Step (Orbit.a m j) (Orbit.b m j) ∧ Step (Orbit.b m j) (Orbit.c m j) ∧
    Step (Orbit.c m j) (Orbit.d m j) ∧ Step (Orbit.d m j) (Orbit.a m (j+1))

theorem explicit_eventual_seeds (k : Nat) : EventualSeed (seed k) :=
  ⟨seed_shape k, seed_minimal k, fun _ => seed_orbit_avoids_palindromes k,
    2*k+1, enters_four_phases k, Orbit.four_phases (2*k+1)⟩

theorem arbitrarily_large_eventual_seeds (bound : Nat) :
    ∃ w : Word, bound < value w ∧ EventualSeed w := by
  refine ⟨seed bound,?_,explicit_eventual_seeds _⟩
  change bound < value (tiled w0 bound)
  rw [tiled_value _ _ (by decide)]
  change bound < 1144 * geom 16384 bound
  have hk (k : Nat) : k < geom 16384 k := by
    induction k with
    | zero => decide
    | succ k ih => simp only [geom]; omega
  have := hk bound
  omega

#print axioms no_image_100_00
#print axioms arbitrarily_large_eventual_seeds

def FromSeed (k : Nat) (w : Word) : Prop := w = seed k ∨ Walk (seed k) w

private theorem orbit_of_seed {k w} (h : FromSeed k w) : Along k w := by
  have closure {x y : Word} (path : Walk x y) : Along k x → Along k y := by
    induction path with
    | single s => exact fun h => along_step h s
    | next _ s ih => exact fun h => along_step (ih h) s
  have start : Along k (seed k) := Or.inl rfl
  exact h.elim (fun e => e ▸ start) (fun path => closure path start)

private theorem step_after_track {m x y} (h : Orbit.InOrbit m x) (s : Step x y) :
    Orbit.InOrbit m y := by
  rcases h with rfl | path
  · exact Or.inr (.single s)
  · exact Or.inr (.next path s)

private theorem forward {k x} (h : Along k x) : ∃ y, Step x y := by
  obtain ⟨s0,s1,s2,s3⟩ := seed_steps k
  rcases h with rfl | rfl | rfl | rfl | tr
  · exact ⟨_,s0⟩
  · exact ⟨_,s1⟩
  · exact ⟨_,s2⟩
  · exact ⟨_,s3⟩
  · rcases Orbit.orbit_on_track tr with ⟨j,hj|hj⟩ | ⟨j,hj|hj⟩ <;> subst x
    · exact ⟨_, (Orbit.four_phases _ _).1⟩
    · exact ⟨_, (Orbit.four_phases _ _).2.2.1⟩
    · exact ⟨_, (Orbit.four_phases _ _).2.1⟩
    · exact ⟨_, (Orbit.four_phases _ _).2.2.2⟩

private theorem after_four {k v x y z t} (h : Along k v)
    (s : Step v x) (p : Step x y) (q : Step y z) (r : Step z t) : Orbit.InOrbit (2*k+1) t := by
  obtain ⟨s0,s1,s2,s3⟩ := seed_steps k
  rcases h with rfl | rfl | rfl | rfl | tr
  · obtain rfl := successor_unique s0 s
    obtain rfl := successor_unique s1 p
    obtain rfl := successor_unique s2 q
    exact Or.inl (successor_unique r s3)
  · obtain rfl := successor_unique s1 s
    obtain rfl := successor_unique s2 p
    obtain rfl := successor_unique s3 q
    exact Or.inr (.single r)
  · obtain rfl := successor_unique s2 s
    obtain rfl := successor_unique s3 p
    exact Or.inr (.next (.single q) r)
  · obtain rfl := successor_unique s3 s
    exact Or.inr (.next (.next (.single p) q) r)
  · exact step_after_track (step_after_track (step_after_track (step_after_track tr s) p) q) r

theorem seed_orbits_pairwise_disjoint {k j : Nat} (ne : k ≠ j) {w : Word}
    (hk : FromSeed k w) (hj : FromSeed j w) : False := by
  have k0 := orbit_of_seed hk
  have j0 := orbit_of_seed hj
  obtain ⟨x,s⟩ := forward k0
  obtain ⟨y,p⟩ := forward (along_step k0 s)
  obtain ⟨z,q⟩ := forward (along_step (along_step k0 s) p)
  obtain ⟨t,r⟩ := forward (along_step (along_step (along_step k0 s) p) q)
  exact Orbit.disjoint_orbits (by omega) (after_four k0 s p q r) (after_four j0 s p q r)

#print axioms seed_orbits_pairwise_disjoint

end A306517.Seeds
