import Target

open List

-- Each positive part is a run of one sign, with signs alternating.
private def encodeRuns (b : Bool) : List ℕ → List Bool
  | [] => []
  | k :: ks => replicate k b ++ encodeRuns (!b) ks

private def extendFirst : List ℕ → List ℕ
  | [] => [1]
  | k :: ks => (k + 1) :: ks

private def decodeRuns (b : Bool) : List Bool → List ℕ
  | [] => [1]
  | c :: cs =>
    if b = c then extendFirst (decodeRuns c cs) else 1 :: decodeRuns c cs

private theorem decode_positive (b : Bool) (l : List Bool) :
    ∀ k ∈ decodeRuns b l, 0 < k := by
  induction l generalizing b with
  | nil => simp [decodeRuns]
  | cons c cs ih =>
    rw [decodeRuns]
    split
    · generalize hd : decodeRuns c cs = parts
      cases parts with
      | nil => simp [extendFirst]
      | cons a as =>
        simp only [extendFirst, mem_cons]
        intro k hk
        rcases hk with rfl | hk
        · omega
        · exact ih c k (hd ▸ mem_cons_of_mem _ hk)
    · simp only [mem_cons]
      intro k hk
      rcases hk with rfl | hk
      · omega
      · exact ih c k hk

private theorem encode_extend (b : Bool) (l : List ℕ) :
    encodeRuns b (extendFirst l) = b :: encodeRuns b l := by
  cases l <;> simp [extendFirst, encodeRuns, replicate_succ]

private theorem encode_decode (b : Bool) (l : List Bool) :
    encodeRuns b (decodeRuns b l) = b :: l := by
  induction l generalizing b with
  | nil => simp [decodeRuns, encodeRuns]
  | cons c cs ih =>
    rw [decodeRuns]
    split
    · rename_i h
      subst c
      rw [encode_extend, ih]
    · rename_i h
      have hflip : !b = c := by cases b <;> cases c <;> simp_all
      cases b <;> cases c <;> simp_all [encodeRuns]

private theorem encode_length (b : Bool) (l : List ℕ) :
    (encodeRuns b l).length = l.sum := by
  induction l generalizing b with
  | nil => rfl
  | cons k ks ih => simp [encodeRuns, ih]

private theorem decode_encode_tail (b : Bool) (k : ℕ) (l : List ℕ)
    (hp : ∀ x ∈ l, 0 < x) :
    decodeRuns b (replicate k b ++ encodeRuns (!b) l) = (k + 1) :: l := by
  induction l generalizing b k with
  | nil =>
    induction k with
    | zero => simp [encodeRuns, decodeRuns]
    | succ k ih =>
      change decodeRuns b (b :: (replicate k b ++ encodeRuns (!b) [])) = _
      rw [decodeRuns, ite_eq_left rfl, ih]
      rfl
  | cons a as ih =>
    have ha : 0 < a := hp a (mem_cons_self)
    have has : ∀ x ∈ as, 0 < x := fun x hx => hp x (mem_cons_of_mem a hx)
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    have hnext := ih (!b) a has
    simp only [Bool.not_not] at hnext
    induction k with
    | zero =>
      simpa [encodeRuns, replicate_succ, decodeRuns, Bool.not_ne_self] using
        congrArg (List.cons 1) hnext
    | succ k inner =>
      change decodeRuns b (b :: (replicate k b ++ encodeRuns (!b) ((a + 1) :: as))) = _
      rw [decodeRuns, ite_eq_left rfl, inner]
      rfl

private def weight (word : List Bool) : ℤ :=
  (word.map (fun b => if b then (1 : ℤ) else -1)).sum

private theorem weight_encode (b : Bool) (l : List ℕ) :
    weight (encodeRuns b l) =
      (if b then (1 : ℤ) else -1) *
      (∑ i : Fin l.length, (-1 : ℤ) ^ (i : ℕ) * (l.get i : ℤ)) := by
  induction l generalizing b with
  | nil => simp [weight, encodeRuns]
  | cons k ks ih =>
    simp only [encodeRuns, weight, map_append, sum_append]
    change (map (fun b => if b then (1 : ℤ) else -1) (replicate k b)).sum +
      weight (encodeRuns (!b) ks) = _
    rw [ih, map_replicate, sum_replicate]
    change _ = _ * ∑ i : Fin (ks.length + 1), _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, pow_zero, List.get_cons_zero,
      one_mul, pow_succ, nsmul_eq_mul]
    have hsum : (∑ j : Fin ks.length,
        (-1 : ℤ) ^ (j : ℕ) * (-1) * (ks.get j : ℤ)) =
        -(∑ j : Fin ks.length, (-1 : ℤ) ^ (j : ℕ) * (ks.get j : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    change _ = _ * ((k : ℤ) + ∑ j : Fin ks.length,
      (-1 : ℤ) ^ (j : ℕ) * (-1) * (ks.get j : ℤ))
    rw [hsum]
    cases b <;> simp
    ring

private theorem reverse_weight (l : List ℕ) :
    weight (encodeRuns true l.reverse) = revAltSum l := by
  simp only [weight_encode, ite_true, one_mul]
  let e : Fin l.reverse.length ≃ Fin l.length :=
    (finCongr (List.length_reverse (as := l))).trans Fin.revPerm
  symm
  apply Fintype.sum_equiv e.symm
  intro i
  have hi := i.isLt
  have hidx : (e.symm i : ℕ) = l.length - 1 - (i : ℕ) := by
    simp [e, Fin.rev]
    omega
  have hget : l.reverse.get (e.symm i) = l.get i := by
    have hb : l.length - 1 - (e.symm i : ℕ) < l.length := by omega
    rw [List.get_reverse' l (e.symm i) hb]
    congr 1
    apply Fin.ext
    simp only [hidx]
    omega
  change (-1 : ℤ) ^ (l.length - 1 - (i : ℕ)) * (l.get i : ℤ) =
    (-1 : ℤ) ^ (e.symm i : ℕ) * (l.reverse.get (e.symm i) : ℤ)
  rw [hidx, hget]

private theorem first_positive (n : ℕ) (c : Composition (n+1)) :
    ∃ l : List Bool, encodeRuns true c.blocks.reverse = true :: l := by
  cases h : c.blocks.reverse with
  | nil =>
    have hlen : (encodeRuns true c.blocks.reverse).length = n+1 := by
      rw [encode_length, List.sum_reverse, c.blocks_sum]
    simp [h, encodeRuns] at hlen
  | cons a as =>
    have ha : 0 < a := c.blocks_pos (by rw [← List.mem_reverse, h]; simp)
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    exact ⟨replicate a true ++ encodeRuns false as, by simp [encodeRuns, replicate_succ]⟩

private def compToWord (n : ℕ) (c : Composition (n+1)) : List.Vector Bool n :=
  ⟨(encodeRuns true c.blocks.reverse).tail, by
    obtain ⟨l, hl⟩ := first_positive n c
    have hlen : (encodeRuns true c.blocks.reverse).length = n+1 := by
      rw [encode_length, List.sum_reverse, c.blocks_sum]
    rw [hl] at *
    simpa using hlen⟩

private def wordToComp (n : ℕ) (w : List.Vector Bool n) : Composition (n+1) where
  blocks := (decodeRuns true w.toList).reverse
  blocks_pos := fun h => decode_positive true w.toList _ (List.mem_reverse.mp h)
  blocks_sum := by
    rw [List.sum_reverse, ← encode_length true, encode_decode]
    simp

private theorem comp_eq_of_blocks {n : ℕ} (a b : Composition n) (h : a.blocks = b.blocks) :
    a = b := by
  cases a
  cases b
  cases h
  rfl

private def compWordEquiv (n : ℕ) : Composition (n+1) ≃ List.Vector Bool n where
  toFun := compToWord n
  invFun := wordToComp n
  left_inv c := by
    obtain ⟨l, hl⟩ := first_positive n c
    have hdecode : decodeRuns true l = c.blocks.reverse := by
      cases hc : c.blocks.reverse with
      | nil => simp [hc, encodeRuns] at hl
      | cons k ks =>
        have hk : 0 < k := c.blocks_pos (by rw [← List.mem_reverse, hc]; simp)
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        have htail : replicate k true ++ encodeRuns false ks = l := by
          simpa [hc, encodeRuns, replicate_succ] using hl
        rw [← htail]
        exact decode_encode_tail true k ks
          (fun x hx => c.blocks_pos (by rw [← List.mem_reverse, hc]; exact mem_cons_of_mem _ hx))
    apply comp_eq_of_blocks
    change (decodeRuns true (encodeRuns true c.blocks.reverse).tail).reverse = _
    rw [hl]
    simp [hdecode]
  right_inv w := by
    apply Subtype.ext
    change (encodeRuns true ((decodeRuns true w.toList).reverse).reverse).tail = w.toList
    simp [encode_decode]

private theorem weight_count (l : List Bool) :
    weight l = (l.length : ℤ) - 2 * (l.count false : ℤ) := by
  induction l with
  | nil => simp [weight]
  | cons b l ih =>
    cases b <;> simp [weight] at * <;> omega

private theorem nonnegative_iff_count (n : ℕ) (c : Composition (n+1)) :
    0 ≤ revAltSum c.blocks ↔ ((compWordEquiv n c).toList.count false) ≤ (n+1)/2 := by
  obtain ⟨l, hl⟩ := first_positive n c
  have hlen : l.length = n := by
    have h := encode_length true c.blocks.reverse
    rw [hl, List.sum_reverse, c.blocks_sum] at h
    simpa using h
  have hcount : (compWordEquiv n c).toList.count false = l.count false := by
    change (encodeRuns true c.blocks.reverse).tail.count false = _
    rw [hl]
    rfl
  rw [hcount, ← reverse_weight, hl, weight_count]
  simp [hlen]
  omega

private def falsePositions (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun f := Finset.univ.filter (fun i => f i = false)
  invFun s i := if i ∈ s then false else true
  left_inv f := by
    funext i
    cases h : f i <;> simp [h]
  right_inv s := by
    ext i
    by_cases h : i ∈ s <;> simp [h]

private theorem count_bound (n : ℕ) (s : Finset (Fin n)) (k : ℕ) :
    s ∈ (Finset.range (k+1)).biUnion
      (fun j => (Finset.univ : Finset (Fin n)).powersetCard j) ↔ s.card ≤ k := by
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ,
    true_and]
  exact ⟨fun ⟨j, hj, h⟩ => h.symm ▸ Nat.lt_succ_iff.mp hj,
    fun h => ⟨s.card, Nat.lt_succ_iff.mpr h, rfl⟩⟩

private theorem composition_count (n : ℕ) :
    H (n+1) = ∑ j ∈ Finset.range ((n+1)/2+1), n.choose j := by
  let k := (n+1)/2
  let u : Finset (Fin n) := Finset.univ
  let e := (compWordEquiv n).trans ((Equiv.vectorEquivFin Bool n).trans (falsePositions n))
  let family := (Finset.range (k+1)).biUnion (fun j => u.powersetCard j)
  have hsub (c : Composition (n+1)) : 0 ≤ revAltSum c.blocks ↔ e c ∈ family := by
    rw [count_bound, nonnegative_iff_count]
    have hcard : (e c).card = (compWordEquiv n c).toList.count false :=
      Fin.card_filter_univ_eq_vector_get_eq_count false (compWordEquiv n c)
    rw [hcard]
  have hcount : H (n+1) = family.card := by
    unfold H
    rw [← Fintype.card_subtype, ← Fintype.card_coe]
    exact Fintype.card_congr (e.subtypeEquiv hsub)
  rw [hcount]
  dsimp only [family]
  rw [Finset.card_biUnion]
  · simp [u, k, Finset.card_powersetCard]
  · intro j hj l hl hne
    change Disjoint (u.powersetCard j) (u.powersetCard l)
    rw [Finset.disjoint_left]
    intro s hs ht
    exact hne ((Finset.mem_powersetCard.mp hs).2.symm.trans (Finset.mem_powersetCard.mp ht).2)

private theorem total_count (n : ℕ) : H n + J n = 2 ^ (n-1) := by
  unfold H J
  simp only [← not_le]
  rw [Finset.card_filter_add_card_filter_not]
  simp only [Finset.card_univ, composition_card]

private theorem even_count (r : ℕ) (hr : 1 ≤ r)
    (hH : H (2*r) = ∑ j ∈ Finset.range ((2*r)/2+1), (2*r-1).choose j)
    (hJ : (J (2*r) : ℤ) = 2 ^ (2*r-1) - (H (2*r) : ℤ)) :
    2 * (H (2*r) : ℤ) = 2 * 4 ^ (r-1) + ((2*r).choose r : ℤ) ∧
      (J (2*r) : ℤ) = 4 ^ (r-1) - ((2*r-1).choose (r-1) : ℤ) := by
  have hhalf := Nat.sum_range_choose_halfway (r-1)
  rw [show 2 * (r-1) + 1 = 2*r-1 by omega, show r-1+1=r by omega] at hhalf
  rw [show (2*r)/2+1=r+1 by omega, Finset.sum_range_succ, hhalf] at hH
  have heq : (2*r-1).choose r = (2*r-1).choose (r-1) := by
    rw [← Nat.choose_symm (show r-1 ≤ 2*r-1 by omega), show 2*r-1-(r-1)=r by omega]
  have hc : (2*r).choose r = (2*r-1).choose (r-1) + (2*r-1).choose r := by
    have h := Nat.choose_succ_succ' (2*r-1) (r-1)
    rwa [show 2*r-1+1=2*r by omega, show r-1+1=r by omega] at h
  have hpow : (2 : ℤ) ^ (2*r-1) = 2 * 4 ^ (r-1) := by
    rw [show 2*r-1 = 1+2*(r-1) by omega, pow_add, pow_mul]
    norm_num
  rw [hpow] at hJ
  have hHi : (H (2*r) : ℤ) = 4 ^ (r-1) + ((2*r-1).choose r : ℤ) := by exact_mod_cast hH
  have hci : ((2*r).choose r : ℤ) =
      ((2*r-1).choose (r-1) : ℤ) + ((2*r-1).choose r : ℤ) := by exact_mod_cast hc
  have heqi : ((2*r-1).choose r : ℤ) = ((2*r-1).choose (r-1) : ℤ) := by exact_mod_cast heq
  constructor <;> linarith

theorem wishpool_solution : wishpool_target_prop := by
  have hpos (m : ℕ) (hm : 1 ≤ m) :
      H m = ∑ j ∈ Finset.range (m/2+1), (m-1).choose j ∧
        (J m : ℤ) = 2 ^ (m-1) - (H m : ℤ) := by
    constructor
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      simpa using composition_count n
    · have h : (H m : ℤ) + (J m : ℤ) = 2 ^ (m-1) := by exact_mod_cast total_count m
      linarith
  have hJ0 : J 0 = 0 := by simp [J, revAltSum, fun c : Composition 0 => c.blocks_eq_nil.mpr rfl]
  have hH0 : H 0 = 1 := by simpa [hJ0] using total_count 0
  exact ⟨hH0, hJ0, hpos, fun r hr => even_count r hr (hpos _ (by omega)).1 (hpos _ (by omega)).2⟩
