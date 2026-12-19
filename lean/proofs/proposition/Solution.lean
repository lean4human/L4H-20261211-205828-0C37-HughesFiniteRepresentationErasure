import Target

/-!
A positive answer to Hughes's Finite Representation-Erasure Problem.

Over the two-letter alphabet with `a = 1` and `b = 0`, take the source language
`A = {ε, aaa}` and the base language `B` of all words with exactly two `b`s and
zero, three or six `a`s, except `ababa`. Every singleton spectrum is an initial
interval, while the spectrum of the pair is `{1, 3}`: the word `ababa` needs three
insertion factors, and every word reachable with two factors is also reachable with one.
-/

/-- Insertion of a word of `A` into a word of `B` with exactly `k` factors. -/
def HughesErasure.Ins (A B : Set (List (Fin 2))) (k : Nat) (w : List (Fin 2)) : Prop :=
  0 < k ∧
    ∃ (pieces : List (List (Fin 2) × List (Fin 2))) (tail : List (Fin 2)),
      pieces.length = k ∧
        (pieces.map Prod.snd).flatten ∈ A ∧
        ((pieces.map Prod.fst).flatten ++ tail) ∈ B ∧
        (pieces.map (fun p => p.1 ++ p.2)).flatten ++ tail = w

/-- A degree that is the minimum insertion degree of some word. -/
def HughesErasure.Spec (A B : Set (List (Fin 2))) (k : Nat) : Prop :=
  ∃ w : List (Fin 2),
    HughesErasure.Ins A B k w ∧ ∀ j : Nat, 0 < j → j < k → ¬ HughesErasure.Ins A B j w

/-- The source language `{ε, aaa}`. -/
def HughesErasure.srcLang : Set (List (Fin 2)) :=
  {w | w = [] ∨ w = [1, 1, 1]}

/-- The base language: two `b`s, and zero, three or six `a`s, except `ababa`. -/
def HughesErasure.baseLang : Set (List (Fin 2)) :=
  {v | v.count 0 = 2 ∧ (v.count 1 = 0 ∨ v.count 1 = 3 ∨ v.count 1 = 6) ∧
    v ≠ ([1, 0, 1, 0, 1] : List (Fin 2))}

theorem HughesErasure.fin2 (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

theorem HughesErasure.length_eq_counts (l : List (Fin 2)) :
    l.length = l.count 0 + l.count 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
      rcases HughesErasure.fin2 x with rfl | rfl <;> simp [ih] <;> omega

/-- Counting letters through an insertion. -/
theorem HughesErasure.count_insert (c : Fin 2) :
    ∀ (pieces : List (List (Fin 2) × List (Fin 2))) (tail : List (Fin 2)),
      ((pieces.map (fun p => p.1 ++ p.2)).flatten ++ tail).count c =
        ((pieces.map Prod.snd).flatten).count c +
          ((pieces.map Prod.fst).flatten ++ tail).count c
  | [], tail => by simp
  | p :: pieces, tail => by
      have ih := HughesErasure.count_insert c pieces tail
      simp only [List.map_cons, List.flatten_cons, List.count_append, List.append_assoc] at ih ⊢
      omega

/-- With an empty source word the inserted word is the base word. -/
theorem HughesErasure.flatten_of_empty_source
    (pieces : List (List (Fin 2) × List (Fin 2)))
    (h : (pieces.map Prod.snd).flatten = []) :
    (pieces.map (fun p => p.1 ++ p.2)).flatten = (pieces.map Prod.fst).flatten := by
  have hMaps : pieces.map (fun p => p.1 ++ p.2) = pieces.map Prod.fst := by
    apply List.map_congr_left
    intro p hp
    have hSnd := List.flatten_eq_nil_iff.mp h p.2 (List.mem_map_of_mem hp)
    simp [hSnd]
  rw [hMaps]

/-- One factor suffices for a base word when the empty word is a source word. -/
theorem HughesErasure.ins_one_of_mem {A B : Set (List (Fin 2))} {w : List (Fin 2)}
    (hA : ([] : List (Fin 2)) ∈ A) (hB : w ∈ B) : HughesErasure.Ins A B 1 w := by
  refine ⟨by omega, [([], [])], w, rfl, ?_, ?_, ?_⟩
  · simpa using hA
  · simpa using hB
  · simp

/-- One factor suffices to insert a source word as a single block. -/
theorem HughesErasure.ins_one_split {A B : Set (List (Fin 2))} {p u s : List (Fin 2)}
    (hA : u ∈ A) (hB : p ++ s ∈ B) : HughesErasure.Ins A B 1 (p ++ u ++ s) := by
  refine ⟨by omega, [(p, u)], s, rfl, ?_, ?_, ?_⟩
  · simpa using hA
  · simpa using hB
  · simp

/-- If every factor carries a source letter, the number of factors is at most the
length of the source word. -/
theorem HughesErasure.length_le_of_nonempty :
    ∀ (pieces : List (List (Fin 2) × List (Fin 2))),
      (∀ p ∈ pieces, p.2 ≠ []) → pieces.length ≤ ((pieces.map Prod.snd).flatten).length
  | [], _ => by simp
  | p :: pieces, h => by
      have hp : p.2 ≠ [] := h p (List.mem_cons_self ..)
      have hrest := HughesErasure.length_le_of_nonempty pieces
        (fun q hq => h q (List.mem_cons_of_mem _ hq))
      have hpos : 0 < p.2.length := List.length_pos_iff.mpr hp
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
      omega

/-- A factor with an empty source part can be merged into its neighbour. -/
theorem HughesErasure.ins_reduce {A B : Set (List (Fin 2))} {k : Nat} {w : List (Fin 2)}
    (hk : 1 ≤ k) (hAlen : ∀ y ∈ A, y.length ≤ k) (h : HughesErasure.Ins A B (k + 1) w) :
    HughesErasure.Ins A B k w := by
  obtain ⟨_, pieces, tail, hlen, hA, hB, hw⟩ := h
  by_cases hall : ∀ p ∈ pieces, p.2 ≠ []
  · have := HughesErasure.length_le_of_nonempty pieces hall
    have := hAlen _ hA
    omega
  · push Not at hall
    obtain ⟨q, hq, hq2⟩ := hall
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hq
    obtain ⟨x, y⟩ := q
    simp only at hq2
    subst hq2
    cases l2 with
    | nil =>
        refine ⟨by omega, l1, x ++ tail, ?_, ?_, ?_, ?_⟩
        · simp at hlen
          omega
        · simpa using hA
        · simpa [List.append_assoc] using hB
        · simpa [List.append_assoc] using hw
    | cons r l2 =>
        obtain ⟨x', y'⟩ := r
        refine ⟨by omega, l1 ++ (x ++ x', y') :: l2, tail, ?_, ?_, ?_, ?_⟩
        · simp at hlen ⊢
          omega
        · simpa using hA
        · simpa [List.append_assoc] using hB
        · simpa [List.append_assoc] using hw

/-- Minimum degrees of a singleton pair are bounded by the source length. -/
theorem HughesErasure.spec_le {u v : List (Fin 2)} {r : Nat}
    (h : HughesErasure.Spec {u} {v} r) : r ≤ max 1 u.length := by
  obtain ⟨w, hw, hmin⟩ := h
  by_contra hr
  push Not at hr
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hAlen : ∀ y ∈ ({u} : Set (List (Fin 2))), y.length ≤ k := by
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    omega
  exact hmin k (by omega) (by omega) (HughesErasure.ins_reduce hk hAlen hw)

/-- For `u = aaa` and a base word with a `b`, the degree two is attained. -/
theorem HughesErasure.spec_two (v : List (Fin 2)) (hv : (0 : Fin 2) ∈ v) :
    HughesErasure.Spec {[1, 1, 1]} {v} 2 := by
  refine ⟨[1, 1] ++ v ++ [1], ⟨by omega, [([], [1, 1]), (v, [1])], [], rfl, ?_, ?_, ?_⟩, ?_⟩
  · simp
  · simp
  · simp
  · intro j hj hj2
    obtain rfl : j = 1 := by omega
    rintro ⟨_, pieces, tail, hlen, hA, hB, hw⟩
    obtain ⟨⟨x, y⟩, rfl⟩ := List.length_eq_one_iff.mp hlen
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, Set.mem_singleton_iff] at hA hB hw
    subst hA
    subst hB
    have hidx := congrArg (List.idxOf (0 : Fin 2)) hw
    by_cases hx : (0 : Fin 2) ∈ x
    · have e1 : List.idxOf (0 : Fin 2) (x ++ [1, 1, 1] ++ tail) = List.idxOf 0 x := by
        rw [List.append_assoc, List.idxOf_append_of_mem hx]
      have e2 : List.idxOf (0 : Fin 2) ([1, 1] ++ (x ++ tail) ++ [1]) = 2 + List.idxOf 0 x := by
        rw [List.append_assoc, List.idxOf_append_of_notMem (by simp),
          List.append_assoc, List.idxOf_append_of_mem hx]
        simp
      omega
    · have ht : (0 : Fin 2) ∈ tail := by
        rcases List.mem_append.mp hv with h | h
        · exact absurd h hx
        · exact h
      have e1 : List.idxOf (0 : Fin 2) (x ++ [1, 1, 1] ++ tail) =
          x.length + (3 + List.idxOf 0 tail) := by
        rw [List.append_assoc, List.idxOf_append_of_notMem hx,
          List.idxOf_append_of_notMem (by simp)]
        simp
      have e2 : List.idxOf (0 : Fin 2) ([1, 1] ++ (x ++ tail) ++ [1]) =
          2 + (x.length + List.idxOf 0 tail) := by
        rw [List.append_assoc, List.idxOf_append_of_notMem (by simp),
          List.append_assoc, List.idxOf_append_of_notMem hx,
          List.idxOf_append_of_mem ht]
        simp
      omega

/-- Every singleton spectrum of the pair `(A, B)` is an initial interval. -/
theorem HughesErasure.singleton_initial :
    ∀ u ∈ HughesErasure.srcLang, ∀ v ∈ HughesErasure.baseLang, ∀ q r : Nat, 0 < q → q ≤ r →
      HughesErasure.Spec ({u} : Set (List (Fin 2))) ({v} : Set (List (Fin 2))) r →
        HughesErasure.Spec ({u} : Set (List (Fin 2))) ({v} : Set (List (Fin 2))) q := by
  intro u hu v hv q r hq hqr hr
  have hle := HughesErasure.spec_le hr
  rcases hu with rfl | rfl
  · simp at hle
    obtain rfl : q = r := by omega
    exact hr
  · simp at hle
    have hv0 : (0 : Fin 2) ∈ v := by
      apply List.count_pos_iff.mp
      rw [hv.1]
      omega
    rcases (show q = 1 ∨ q = 2 ∨ q = r by omega) with rfl | rfl | rfl
    · refine ⟨[] ++ [1, 1, 1] ++ v, HughesErasure.ins_one_split rfl (by simp), ?_⟩
      intro j hj hj1
      omega
    · exact HughesErasure.spec_two v hv0
    · exact hr

/-- A word over `{a, b}` without `aaa` has at most twice as many `a`s as `b`s, plus two. -/
theorem HughesErasure.ones_bound :
    ∀ l : List (Fin 2), ¬ [1, 1, 1] <:+: l → l.count 1 ≤ 2 * l.count 0 + 2
  | [], _ => by simp
  | [x], _ => by rcases HughesErasure.fin2 x with rfl | rfl <;> simp
  | [x, y], _ => by
      rcases HughesErasure.fin2 x with rfl | rfl <;> rcases HughesErasure.fin2 y with rfl | rfl <;>
        simp
  | x :: y :: z :: l, h => by
      rcases HughesErasure.fin2 x with rfl | rfl
      · have ih := HughesErasure.ones_bound (y :: z :: l) (fun hi => h (List.infix_cons hi))
        simp only [List.count_cons] at ih ⊢
        simp at ih ⊢
        omega
      · rcases HughesErasure.fin2 y with rfl | rfl
        · have ih := HughesErasure.ones_bound (z :: l)
            (fun hi => h (List.infix_cons (List.infix_cons hi)))
          simp only [List.count_cons] at ih ⊢
          simp at ih ⊢
          omega
        · rcases HughesErasure.fin2 z with rfl | rfl
          · have ih := HughesErasure.ones_bound l
              (fun hi => h (List.infix_cons (List.infix_cons (List.infix_cons hi))))
            simp only [List.count_cons] at ih ⊢
            simp at ih ⊢
            omega
          · exact absurd ⟨[], l, rfl⟩ h

/-- A source piece inside `ababa` and `aaa` has length at most one. -/
theorem HughesErasure.piece_length_le_one (piece : List (Fin 2))
    (hSource : piece <:+: [1, 1, 1]) (hWord : piece <:+: ([1, 0, 1, 0, 1] : List (Fin 2))) :
    piece.length ≤ 1 := by
  rcases piece with _ | ⟨c, _ | ⟨d, rest⟩⟩
  · simp
  · simp
  have hc : c = 1 := by simpa using hSource.mem (by simp : c ∈ c :: d :: rest)
  have hd : d = 1 := by simpa using hSource.mem (by simp : d ∈ c :: d :: rest)
  subst hc
  subst hd
  have hAdj : ([1, 1] : List (Fin 2)) <:+: ([1, 0, 1, 0, 1] : List (Fin 2)) :=
    (List.prefix_append [1, 1] rest).isInfix.trans hWord
  exact absurd hAdj (by decide)

/-- The word `ababa` needs at least three insertion factors. -/
theorem HughesErasure.alt_needs_three {k : Nat}
    (h : HughesErasure.Ins HughesErasure.srcLang HughesErasure.baseLang k ([1, 0, 1, 0, 1] : List (Fin 2))) :
    3 ≤ k := by
  obtain ⟨_, pieces, tail, hlen, hA, hB, hw⟩ := h
  rcases hA with hEmpty | hTriple
  · rw [HughesErasure.flatten_of_empty_source pieces hEmpty] at hw
    rw [hw] at hB
    exact absurd rfl hB.2.2
  · have hle : ∀ p ∈ pieces, p.2.length ≤ 1 := by
      intro p hp
      apply HughesErasure.piece_length_le_one
      · rw [← hTriple]
        exact List.infix_of_mem_flatten (List.mem_map_of_mem hp)
      · rw [← hw]
        have h1 : p.1 ++ p.2 <:+: (pieces.map (fun p => p.1 ++ p.2)).flatten :=
          List.infix_of_mem_flatten (List.mem_map_of_mem (f := fun p => p.1 ++ p.2) hp)
        have h2 : p.2 <:+: p.1 ++ p.2 := (List.suffix_append p.1 p.2).isInfix
        exact h2.trans (h1.trans (List.prefix_append _ tail).isInfix)
    have hsum : ((pieces.map Prod.snd).flatten).length ≤ pieces.length := by
      clear hTriple hw hB hlen
      induction pieces with
      | nil => simp
      | cons p ps ih =>
          have hp := hle p (List.mem_cons_self ..)
          have hr := ih (fun q hq => hle q (List.mem_cons_of_mem _ hq))
          simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
          omega
    rw [hTriple] at hsum
    simp at hsum
    omega

/-- Every word reachable with two factors is reachable with one. -/
theorem HughesErasure.no_degree_two :
    ¬ HughesErasure.Spec HughesErasure.srcLang HughesErasure.baseLang 2 := by
  rintro ⟨w, h2, hmin⟩
  apply hmin 1 (by omega) (by omega)
  have h2' := h2
  obtain ⟨_, pieces, tail, hlen, hA, hB, hw⟩ := h2
  have hEmptySrc : ([] : List (Fin 2)) ∈ HughesErasure.srcLang := Or.inl rfl
  rcases hA with hEmpty | hTriple
  · rw [HughesErasure.flatten_of_empty_source pieces hEmpty] at hw
    rw [hw] at hB
    exact HughesErasure.ins_one_of_mem hEmptySrc hB
  · obtain ⟨hb0, hb1, _⟩ := hB
    have c0 := HughesErasure.count_insert 0 pieces tail
    have c1 := HughesErasure.count_insert 1 pieces tail
    rw [hw, hTriple] at c0 c1
    simp only [List.count_append] at c0 c1 hb0 hb1
    have t0 : ([1, 1, 1] : List (Fin 2)).count 0 = 0 := by decide
    have t1 : ([1, 1, 1] : List (Fin 2)).count 1 = 3 := by decide
    rw [t0] at c0
    rw [t1] at c1
    rcases hb1 with h | h | h
    · by_cases hAlt : w = ([1, 0, 1, 0, 1] : List (Fin 2))
      · subst hAlt
        have := HughesErasure.alt_needs_three h2'
        omega
      · exact HughesErasure.ins_one_of_mem hEmptySrc ⟨by omega, by omega, hAlt⟩
    · by_cases hAlt : w = ([1, 0, 1, 0, 1] : List (Fin 2))
      · subst hAlt
        have := HughesErasure.alt_needs_three h2'
        omega
      · exact HughesErasure.ins_one_of_mem hEmptySrc ⟨by omega, by omega, hAlt⟩
    · have hInf : [1, 1, 1] <:+: w := by
        by_contra hn
        have := HughesErasure.ones_bound w hn
        omega
      obtain ⟨p, s, hps⟩ := hInf
      rw [← hps]
      apply HughesErasure.ins_one_split (Or.inr rfl)
      have d0 : (p ++ s).count 0 = 2 := by
        rw [← hps] at c0
        simp [List.count_append] at c0 ⊢
        omega
      have d1 : (p ++ s).count 1 = 6 := by
        rw [← hps] at c1
        simp [List.count_append] at c1 ⊢
        omega
      refine ⟨d0, Or.inr (Or.inr d1), ?_⟩
      intro hAlt
      rw [hAlt] at d1
      exact absurd d1 (by decide)

/-- The word `ababa` has minimum insertion degree three. -/
theorem HughesErasure.degree_three :
    HughesErasure.Spec HughesErasure.srcLang HughesErasure.baseLang 3 := by
  refine ⟨([1, 0, 1, 0, 1] : List (Fin 2)), ⟨by omega, [([], [1]), ([0], [1]), ([0], [1])], [], rfl, ?_, ?_, ?_⟩, ?_⟩
  · exact Or.inr rfl
  · refine ⟨by decide, Or.inl (by decide), by decide⟩
  · rfl
  · intro j hj hj3 h
    have := HughesErasure.alt_needs_three h
    omega

theorem HughesErasure.main :
    ∃ A B : Set (List (Fin 2)),
      A.Finite ∧ B.Finite ∧
        (∀ u ∈ A, ∀ v ∈ B, ∀ q r : Nat, 0 < q → q ≤ r →
          HughesErasure.Spec ({u} : Set (List (Fin 2))) ({v} : Set (List (Fin 2))) r →
            HughesErasure.Spec ({u} : Set (List (Fin 2))) ({v} : Set (List (Fin 2))) q) ∧
        ∃ q r : Nat, 0 < q ∧ q < r ∧ ¬ HughesErasure.Spec A B q ∧ HughesErasure.Spec A B r := by
  refine ⟨HughesErasure.srcLang, HughesErasure.baseLang, ?_, ?_, HughesErasure.singleton_initial,
    2, 3, by omega, by omega, HughesErasure.no_degree_two, HughesErasure.degree_three⟩
  · apply ((Set.finite_singleton ([1, 1, 1] : List (Fin 2))).insert []).subset
    intro w hw
    rcases hw with h | h <;> simp [h]
  · apply (List.finite_length_le (Fin 2) 8).subset
    intro v hv
    obtain ⟨h0, h1, _⟩ := hv
    have hl := HughesErasure.length_eq_counts v
    simp only [Set.mem_ofPred_eq]
    omega

theorem wishpool_solution : wishpool_target_prop :=
  ⟨2, HughesErasure.main⟩
