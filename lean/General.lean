module

public import DHS

@[expose] public section

/-! A deletion bound for arbitrary orders, and its application to small orders.
    All sums and polynomial identities below are over the integers. -/
namespace DHS
open Finset
set_option maxHeartbeats 3000000
variable {I J : Type} [Fintype I] [Fintype J] {A : I → J → ℤ} {q : ℤ}

def twice (x : ℤ) := x * (x - 1)

def highRows (A : I → J → ℤ) (q : ℤ) := univ.filter fun i => q+2 ≤ deg A i

def extra (A : I → J → ℤ) (q : ℤ) (T : Finset I) := ∑ i ∈ T, (deg A i - (q+1))

omit [Fintype I] in
lemma totalHit (A : I → J → ℤ) (S : Finset I) : ∑ j, hit A S j = ∑ i ∈ S, deg A i := by
  unfold hit deg; rw [sum_comm]

omit [Fintype I] in
lemma localCount (bin : Binary A) (lin : LinearRows A) {T S : Finset I} (sub : T ⊆ S) :
    ∑ j, hit A T j * (hit A S j - 1) ≤ (T.card : ℤ) * (S.card - 1 : ℤ) := by
  have p := sum_le_sum (s := T) fun i hi => neighborhood bin lin S (sub hi)
  rw [sum_comm] at p
  simpa only [← sum_mul, sum_const, nsmul_eq_mul, hit] using p

-- S is the set of retained rows. Each marked row in T gets a second copy.
omit [Fintype I] in
lemma weighted (bin : Binary A) (lin : LinearRows A) (q : ℤ) {T S : Finset I} (sub : T ⊆ S) :
    ∑ j, twice (hit A S j - q + hit A T j) ≤
      twice S.card + (Fintype.card J : ℤ)*q*(q+1) - 2*q*(∑ i ∈ S, deg A i) +
      twice T.card + 2*(T.card : ℤ)*(S.card - 1 : ℤ) - 2*(q-1)*(∑ i ∈ T, deg A i) := by
  have e (x k : ℤ) : twice (x-q+k) = x*(x-1) + q*(q+1) - 2*q*x +
      k*(k-1) + 2*(k*(x-1)) - 2*(q-1)*k := by unfold twice; ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    nsmul_eq_mul, totalHit]
  unfold twice
  linarith only [pairBudget bin lin S, pairBudget bin lin T, localCount bin lin sub]

-- Remove t−1 low rows. If there are too few, retain only rows of degree ≥ q+1,
-- including T. This works at *at least* one excess, without trimming entries.
lemma retain (sz : (Fintype.card I : ℤ) = q*q+1)
    (bad : q*(q*q+q+1)+2 ≤ ∑ i, deg A i) {T : Finset I} (ht : T ⊆ highRows A q)
    (pos : 1 ≤ T.card) (fit : 2*(T.card : ℤ) ≤ q*q+2) :
    ∃ S : Finset I, T ⊆ S ∧ (S.card : ℤ) = q*q+2-T.card ∧
      q*(q*q+q+1)+2-q*(T.card-1 : ℤ) ≤ ∑ i ∈ S, deg A i := by
  classical
  let L := univ.filter fun i => deg A i ≤ q
  have hT (i) (hi : i ∈ T) : q+2 ≤ deg A i := (mem_filter.mp (ht hi)).2
  by_cases many : T.card - 1 ≤ L.card
  · obtain ⟨D, hd, dc⟩ := exists_subset_card_eq many
    have du := subset_univ D
    have ds : ∑ i ∈ D, deg A i ≤ ∑ _i ∈ D, q := sum_le_sum fun i hi => (mem_filter.mp (hd hi)).2
    rw [sum_const, nsmul_eq_mul] at ds
    have dn : (D.card : ℤ) = T.card - (1:ℤ) := by omega
    rw [dn] at ds
    refine ⟨univ \ D, ?_, ?_, ?_⟩
    · intro i hi; apply mem_sdiff.mpr; refine ⟨mem_univ _, fun e => ?_⟩
      have le : deg A i ≤ q := (mem_filter.mp (hd e)).2
      have := hT i hi; omega
    · rw [card_sdiff_of_subset du, card_univ]; omega
    · rw [sum_sdiff_eq_sub du]; linarith only [ds,bad]
  · have sub : T ⊆ univ \ L := by
      intro i hi; simp only [mem_sdiff, mem_univ, mem_filter, true_and, L]
      have := hT i hi; omega
    obtain ⟨S, ts, ss, sc⟩ := exists_subsuperset_card_eq (n := (q*q+2-T.card).toNat) sub
      (by omega) (by rw [card_sdiff_of_subset (subset_univ _), card_univ]; omega)
    have sn : (S.card : ℤ) = q*q+2-T.card := by omega
    refine ⟨S,ts,sn,?_⟩
    have p : ∑ i ∈ S, (q+1 + if i ∈ T then (1:ℤ) else 0) ≤ ∑ i ∈ S, deg A i := by
      apply sum_le_sum; intro i hi
      have h := (mem_sdiff.mp (ss hi)).2
      simp only [L, mem_filter, mem_univ, true_and] at h
      split
      · rename_i e; have := hT i e; omega
      · omega
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, sn, sum_ite_mem, inter_eq_right.mpr ts,
        sum_const, nsmul_eq_mul] at p
    linarith only [p]

lemma trimmed (bin : Binary A) (lin : LinearRows A) (hq : 5 ≤ q)
    (sz : (Fintype.card I : ℤ) = q*q+1) (nz : (Fintype.card J : ℤ) = q*q+q+1)
    (bad : q*(q*q+q+1)+2 ≤ ∑ i, deg A i) {T : Finset I} (ht : T ⊆ highRows A q)
    (pos : 1 ≤ T.card) (fit : 2*(T.card : ℤ) ≤ q*q+2) :
    ∃ S : Finset I, T ⊆ S ∧ (S.card : ℤ) = q*q+2-T.card ∧
      ∑ j, twice (hit A S j - q + hit A T j) ≤ (q-1)*(q-2-2*extra A q T) := by
  obtain ⟨S,sub,sn,se⟩ := retain sz bad ht pos fit
  refine ⟨S,sub,sn,?_⟩
  have w := weighted bin lin q sub
  rw [nz,sn] at w
  simp only [extra, sum_sub_distrib, sum_const, nsmul_eq_mul]
  unfold twice at *
  linarith only [w, mul_le_mul_of_nonneg_left se (show 0 ≤ q by omega)]

lemma highSum (ht : T ⊆ highRows A q) : (T.card : ℤ) ≤ extra A q T := by
  have p : ∑ _i ∈ T, (1:ℤ) ≤ extra A q T := by
    apply sum_le_sum; intro i hi
    have := (mem_filter.mp (ht hi)).2; omega
  simpa using p

/-- At one or more excess incidences the total surplus above q+1 is ≤ (q−2)/2. -/
theorem surplus (bin : Binary A) (free : NoRectangle A) (hq : 5 ≤ q)
    (sz : (Fintype.card I : ℤ) = q*q+1) (nz : (Fintype.card J : ℤ) = q*q+q+1)
    (bad : q*(q*q+q+1)+2 ≤ ∑ i, deg A i) :
    2 * extra A q (highRows A q) ≤ q-2 := by
  have bound {T : Finset I} (ht : T ⊆ highRows A q) (pos : 1 ≤ T.card)
      (fit : 2*(T.card : ℤ) ≤ q*q+2) : 2*extra A q T ≤ q-2 := by
    obtain ⟨S,_,_,p⟩ := trimmed bin (rows bin free) hq sz nz bad ht pos fit
    have z := le_trans (sum_nonneg fun j _ => cost (hit A S j - q + hit A T j)) p
    by_contra! b
    exact (not_lt_of_ge z) (mul_neg_of_pos_of_neg (by omega) (by omega))
  by_cases many : (q-2).toNat ≤ (highRows A q).card
  · obtain ⟨T,ht,tc⟩ := exists_subset_card_eq many
    have tn : (T.card : ℤ) = q-2 := by omega
    have p := bound ht (by omega) (by rw [tn]; nlinarith)
    have := highSum ht; omega
  · by_cases e : (highRows A q).card = 0
    · rw [card_eq_zero.mp e]; simp [extra]; omega
    · have lt : ((highRows A q).card : ℤ) < q-2 := by omega
      exact bound (Subset.rfl) (by omega) (by nlinarith)

#print axioms surplus

def lowRows (A : I → J → ℤ) (q : ℤ) := univ.filter fun i => deg A i ≤ q

lemma outsideBudget (bin : Binary A) (lin : LinearRows A)
    (sz : (Fintype.card I : ℤ) = q*q+1) (nz : (Fintype.card J : ℤ) = q*q+q+1)
    {H L : Finset I} (he : H = highRows A q) (le : L = lowRows A q)
    [DecidableEq I] {r : ℤ} (re : r = extra A q H) :
    ∑ j, twice (hit A (univ \ L) j - q + hit A H j) ≤
      q*(q-3) + twice ((H.card : ℤ)-L.card+1) - 2*(q-1)*r - 2*q*(r-1-L.card) := by
  have sub : H ⊆ univ \ L := by
    intro i hi; rw [he] at hi; have := (mem_filter.mp hi).2
    simp only [le, lowRows, mem_sdiff, mem_univ, mem_filter, true_and]; omega
  have sc : ((univ \ L).card : ℤ) = q*q+1-L.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    have := card_le_univ L; omega
  have hh : ∑ i ∈ H, deg A i = (H.card : ℤ)*(q+1)+r := by
    simp only [re, extra, sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
  have se : ∑ i ∈ univ \ L, deg A i = (q*q+1-L.card)*(q+1)+r := by
    have p : ∑ i ∈ univ \ L, deg A i = ∑ i ∈ univ \ L,
        (q+1 + if i ∈ H then deg A i - (q+1) else 0) := by
      apply sum_congr rfl; intro i hi
      simp only [le, lowRows, mem_sdiff, mem_univ, mem_filter, true_and] at hi
      simp only [he, highRows, mem_filter, mem_univ, true_and]; split <;> omega
    rw [p, sum_add_distrib, sum_const, nsmul_eq_mul, sc, sum_ite_mem, inter_eq_right.mpr sub]
    rw [re]; rfl
  have p := weighted bin lin q sub
  rw [nz, se, hh, sc] at p
  unfold twice at *
  linarith only [p]

lemma accounting {H L : Finset I} (he : H = highRows A q) (le : L = lowRows A q)
    (sz : (Fintype.card I : ℤ) = q*q+1) (bad : q*(q*q+q+1)+2 ≤ ∑ i, deg A i)
    {r : ℤ} (re : r = extra A q H) :
    ∑ i ∈ L, (q+1-deg A i) ≤ r-1 := by
  classical
  have e : ∑ i, deg A i = ∑ i, (q+1 + (if i ∈ H then deg A i - (q+1) else 0) -
      (if i ∈ L then q+1-deg A i else 0)) := by
    apply sum_congr rfl; intro i _
    simp only [le, he, lowRows, highRows, mem_filter, mem_univ, true_and]
    split <;> split <;> omega
  rw [e, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, sz,
    sum_ite_mem, univ_inter, sum_ite_mem, univ_inter] at bad
  unfold extra at re; linarith only [bad,re]

-- If z is the number of low rows, a shortfall z < r−1 costs q per unit.
lemma gap (q t z r : ℤ) (hq : 5 ≤ q) (q9 : q ≤ 9) (t1 : 1 ≤ t) (tr : t ≤ r)
    (z0 : 0 ≤ z) (zr : z ≤ r-1) (rr : 2*r ≤ q-2)
    (p : 0 ≤ q*(q-3)+twice (t-z+1)-2*(q-1)*r-2*q*(r-1-z)) :
    r = 3 → z = 2 := by
  intro e; subst r; unfold twice at p
  have u : q = 8 ∨ q = 9 := by omega
  have v : t = 1 ∨ t = 2 ∨ t = 3 := by omega
  by_contra ne; have w : z = 0 ∨ z = 1 := by omega
  rcases u with rfl|rfl <;> rcases v with rfl|rfl|rfl <;> rcases w with rfl|rfl <;> norm_num at p

-- If the column misses at most one other column, every outside high row must
-- meet every point on it. Keep the omitted point y in the inclusion-exclusion sum.
lemma contact (bin : Binary A) (lin : LinearRows A) (dual : LinearRows (fun j i => A i j))
    {r y : I} {c : J} (hr : A r c = 0) (hy : A y c = 1)
    (tight : (Fintype.card J : ℤ) - 1 + hit A univ c ≤
       (∑ i, A i c * (deg A i - 1)) + deg A r) : 1 ≤ ∑ j, A y j * A r j := by
  classical
  by_contra! no
  let u (j : J) := ∑ i, A i c * A i j
  have hu : u c = hit A univ c := by
    apply sum_congr rfl; intro i _; rcases bin i c with b|b <;> simp [b]
  have h : ∑ j, (u j + A r j - u j * A r j) ≤
      ∑ j : J, ((1:ℤ) + if j = c then (hit A univ c - 1) else 0) := by
    apply sum_le_sum; intro j _
    by_cases e : j = c
    · subst j; simp [hr, hu]
    · rw [ite_eq_right e]; have hh : u j ≤ 1 := dual c j (Ne.symm e)
      rcases bin r j with b|b <;> simp [b, hh]
  have p : ∑ j, u j * A r j ≤ ∑ i, (A i c - if i = y then 1 else 0) := by
    simp only [u, sum_mul, mul_assoc]
    rw [sum_comm]
    apply sum_le_sum; intro i _; rw [← mul_sum]
    by_cases yy : i = y
    · subst i; rw [ite_eq_left rfl, hy, one_mul]; omega
    rw [ite_eq_right yy, sub_zero]
    by_cases e : i = r
    · subst i; simp [hr]
    · have hx := lin i r e
      rcases bin i c with b|b <;> simp [b,hx]
  have su : ∑ j, u j = ∑ i, A i c * deg A i := by
    unfold u deg; rw [sum_comm]; simp only [mul_sum]
  rw [sum_sub_distrib, sum_add_distrib, su] at h
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    mul_one, sum_ite_eq', mem_univ, ite_true] at h p
  simp only [mul_sub, mul_one, sum_sub_distrib, deg, hit] at tight h p
  linarith only [tight,h,p]

omit [Fintype I] [Fintype J] in
lemma hits (bin : Binary A) (S : Finset I) (j : J) :
    0 ≤ hit A S j ∧ hit A S j ≤ (S.card : ℤ) := by
  constructor
  · exact sum_nonneg fun i _ => by rcases bin i j with e|e <;> simp [e]
  · have p : hit A S j ≤ ∑ _i ∈ S, (1:ℤ) := sum_le_sum fun i _ => by
      rcases bin i j with e|e <;> simp [e]
    simpa using p

-- A full column has a low point. If there is just one, that point is joined
-- to every high row. This is what supplies the saving of h per low point.
lemma covered (bin : Binary A) (lin : LinearRows A) (dual : LinearRows (fun j i => A i j))
    (hq : 5 ≤ q) (nz : (Fintype.card J : ℤ) = q*q+q+1)
    {H L : Finset I} (he : H = highRows A q) (le : L = lowRows A q)
    (pos : 1 ≤ H.card) (small : L.card ≤ 2) (mind : ∀ i, q ≤ deg A i)
    {c : J} (big : q+1 ≤ hit A univ c) :
    hit A univ c = q+1 ∧ 1 ≤ hit A L c ∧ (hit A L c = 1 →
      ∀ y, A y c = 1 → (H.card : ℤ) ≤ ∑ j, A y j * hit A H j) := by
  classical
  let u := ∑ i, A i c * (deg A i - 1)
  have upper : u ≤ q*q+q := by
    have n := neighborhood (A := fun j i => A i j) (fun j i => bin i j) dual univ (mem_univ c)
    change (∑ i, A i c * (deg A i - 1)) ≤ ((univ : Finset J).card : ℤ) - 1 at n
    rw [card_univ,nz] at n; unfold u; linarith only [n]
  have rel (r) (hr : r ∈ H) : q * hit A univ c + A r c ≤ u + hit A L c := by
    have high : q+2 ≤ deg A r := (mem_filter.mp (he ▸ hr : r ∈ highRows A q)).2
    have p : ∑ i, (q*A i c + if i = r then A i c else 0) ≤
        ∑ i, (A i c * (deg A i - 1) + if i ∈ L then A i c else 0) := by
      apply sum_le_sum; intro i _
      by_cases e : i = r
      · subst i; rw [ite_eq_left rfl]; rcases bin r c with b|b <;> simp only [b, mul_zero, zero_mul,
          mul_one, one_mul] <;> split <;> omega
      · rw [ite_eq_right e]; have := mind i
        simp only [le, lowRows, mem_filter, mem_univ, true_and]
        rcases bin i c with b|b <;> simp only [b, mul_zero, zero_mul, mul_one, one_mul] <;> split <;> omega
    rw [sum_add_distrib, ← mul_sum, sum_ite_eq', ite_eq_left (mem_univ _), sum_add_distrib,
      sum_ite_mem, univ_inter] at p
    exact p
  have bound := (hits bin L c).2
  obtain ⟨r,hr⟩ := card_pos.mp pos
  have base : q*hit A univ c ≤ u + hit A L c := by
    have p := rel r hr; rcases bin r c with b|b <;> omega
  have eq : hit A univ c = q+1 := by
    by_contra ne
    have p := mul_le_mul_of_nonneg_left (show q+2 ≤ hit A univ c by omega) (show 0 ≤ q by omega)
    have t : hit A L c ≤ 2 := by omega
    linarith only [p,t,base,upper,hq]
  rw [eq] at base
  refine ⟨eq, ?_, ?_⟩
  · by_contra! b
    rcases bin r c with e|e
    · have d := outside bin lin dual e
      change u + deg A r ≤ _ at d
      have dx : q+2 ≤ deg A r := (mem_filter.mp (he ▸ hr : r ∈ highRows A q)).2
      rw [nz,eq] at d; linarith only [b,d,base,dx]
    · have p := rel r hr; rw [eq,e] at p; linarith only [p,b,upper]
  · intro one y hy
    have p : ∑ _i ∈ H, (1:ℤ) ≤ ∑ i ∈ H, ∑ j, A y j * A i j := by
      apply sum_le_sum; intro i hi
      rcases bin i c with e|e
      · apply contact bin lin dual e hy
        have di : q+2 ≤ deg A i := (mem_filter.mp (he ▸ hi : i ∈ highRows A q)).2
        rw [nz,eq]; change _ ≤ u + deg A i; linarith only [di,base,one]
      · have m : A y c * A i c ≤ ∑ j, A y j * A i j := by
          apply single_le_sum _ (mem_univ c); intro j _
          rcases bin y j with a|a <;> rcases bin i j with b|b <;> simp [a,b]
        simpa [hy,e] using m
    rw [sum_comm] at p
    simpa only [sum_const,nsmul_eq_mul,mul_one,← mul_sum,hit] using p

-- Cover the positive column deviations by a subset Y of the lows. If one low
-- misses a high, discard it: it could not be the only low on a full column.
lemma saving (bin : Binary A) (lin : LinearRows A) (dual : LinearRows (fun j i => A i j))
    (hq : 5 ≤ q) (nz : (Fintype.card J : ℤ) = q*q+q+1)
    {H L : Finset I} (he : H = highRows A q) (le : L = lowRows A q)
    (pos : 1 ≤ H.card) (small : L.card ≤ 2) (mind : ∀ i, q ≤ deg A i)
    (fit : 2*(H.card : ℤ) ≤ q) :
    ∃ Y ⊆ L, (∀ j, hit A univ j - q ≤ hit A Y j) ∧
        ∑ j, hit A Y j * (1-hit A H j) ≤ (L.card : ℤ)*(q-H.card) := by
  classical
  have cv := fun {c} (e : q+1 ≤ hit A univ c) => covered bin lin dual hq nz he le pos small mind e
  have rearr (Y : Finset I) : ∑ j, hit A Y j * (1-hit A H j) =
      ∑ i ∈ Y, (deg A i - ∑ j, A i j * hit A H j) := by
    simp only [hit, sum_mul]
    rw [sum_comm]; simp only [mul_sub, mul_one, sum_sub_distrib, deg]
  by_cases bad : ∃ i ∈ L, (∑ j, A i j * hit A H j) < (H.card : ℤ)
  · obtain ⟨i,hi,miss⟩ := bad
    refine ⟨L.erase i, erase_subset _ _, ?_, ?_⟩
    · intro j
      have non := (hits bin (L.erase i) j).1
      by_cases b : q+1 ≤ hit A univ j
      · obtain ⟨eq,one,join⟩ := cv b
        have p : hit A (L.erase i) j + A i j = hit A L j := sum_erase_add _ (fun x => A x j) hi
        rcases bin i j with e|e
        · omega
        · have ne : hit A L j ≠ 1 := fun h => not_le.mpr miss (join h i e)
          omega
      · omega
    · rw [rearr]
      have p : ∑ x ∈ L.erase i, (deg A x - ∑ j, A x j * hit A H j) ≤ ∑ _x ∈ L.erase i, q := by
        apply sum_le_sum; intro x hx
        have low : deg A x ≤ q := (mem_filter.mp (le ▸ (mem_of_mem_erase hx) : x ∈ lowRows A q)).2
        have nn : 0 ≤ ∑ j, A x j * hit A H j := sum_nonneg fun j _ =>
          mul_nonneg (by rcases bin x j with b|b <;> simp [b]) (hits bin H j).1
        omega
      have eq : ((L.erase i).card : ℤ) = L.card - (1:ℤ) := by
        rw [card_erase_of_mem hi]; have := card_pos.mpr ⟨i,hi⟩; omega
      rw [sum_const, nsmul_eq_mul, eq] at p
      linarith only [p, fit, mul_le_mul_of_nonneg_right (show (L.card : ℤ) ≤ 2 by omega)
        (show 0 ≤ (H.card : ℤ) by omega)]
  · refine ⟨L,Subset.rfl,?_,?_⟩
    · intro j; have := (hits bin L j).1
      by_cases b : q+1 ≤ hit A univ j
      · obtain ⟨eq,one,_⟩ := cv b; omega
      · omega
    · rw [rearr, ← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum; intro i hi
      have low : deg A i ≤ q := (mem_filter.mp (le ▸ hi : i ∈ lowRows A q)).2
      have good : (H.card : ℤ) ≤ ∑ j, A i j * hit A H j := le_of_not_gt fun e => bad ⟨i,hi,e⟩
      omega

-- The overlap polynomial. n is the weighted column deviation after dropping
-- all lows and duplicating the highs. No search over degrees or graphs.
lemma overlap3 (k a b n : ℤ) (lo : 0 ≤ k) (hi : k ≤ 3) (full : b ≤ a)
    (dev : n ≤ b-a+k) :
    6*(k*(-b)) ≤ 6*(a*(1-k)-b) + 8*twice k + 2*twice n := by
  have cs : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  unfold twice
  rcases cs with rfl|rfl|rfl|rfl
  · linarith only [cost n,full]
  · linarith only [cost n]
  · linarith only [cost (n+1),cost (n+2),dev]
  · linarith only [cost (n+3),dev]

lemma overlap2 (q k a b : ℤ) (lo : 0 ≤ k) (hi : k ≤ 2) (full : b ≤ a)
    (size : k+a ≤ q+b) :
    2*(k*(-b)) ≤ 2*(a*(1-k)-b) + (q-2)*twice k := by
  have cs : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  unfold twice
  rcases cs with rfl|rfl|rfl <;> linarith

-- Collect the two bounds without an enumeration of degree profiles.
lemma clash (q t z r u v w p : ℤ) (hq : 5 ≤ q) (q9 : q ≤ 9)
    (ht : 1 ≤ t) (tr : t ≤ r) (z0 : 0 ≤ z) (zr : z ≤ r-1)
    (rr : 2*r ≤ q-2) (rg : r = 3 → z = 2)
    (charge : (q-1)*r-t ≤ u) (save : v ≤ z*(q-t)-2) (pair : w ≤ twice t)
    (budget : p ≤ q*(q-3)+twice (t-z+1)-2*(q-1)*r-2*q*(r-1-z))
    (small : t ≤ 2 → 2*u ≤ 2*v+(q-2)*w) (large : 6*u ≤ 6*v+8*w+2*p) : False := by
  by_cases b : t ≤ 2
  · have a := small b
    have f := mul_le_mul_of_nonneg_left pair (show 0 ≤ q-2 by omega)
    have g := mul_le_mul_of_nonneg_right zr (show 0 ≤ q-t by omega)
    unfold twice at f
    have l : t = 1 ∨ t = 2 := by omega
    rcases l with rfl|rfl <;> linarith only [a,f,g,charge,save,hq,tr]
  · have et : t = 3 := by omega
    have er : r = 3 := by omega
    have ez := rg er
    have d : q = 8 ∨ q = 9 := by omega
    subst t; subst r; subst z; unfold twice at pair budget
    rcases d with rfl|rfl <;> linarith only [charge,save,pair,budget,large]

/-- The DHS bound for every order from 5 to 9 inclusive. No plane hypothesis. -/
theorem smallOrders (A : I → J → ℤ) (bin : Binary A) (free : NoRectangle A)
    (q : ℤ) (hq : 5 ≤ q) (q9 : q ≤ 9) (sz : (Fintype.card I : ℤ) = q*q+1)
    (nz : (Fintype.card J : ℤ) = q*q+q+1) : ∑ i, deg A i ≤ q*(q*q+q+1)+1 := by
  classical
  by_contra! more
  have bad : q*(q*q+q+1)+2 ≤ ∑ i, deg A i := by omega
  have lin := rows bin free
  have dual : LinearRows (fun j i => A i j) := rows (fun j i => bin i j)
    (fun j c i r a b d e => (free i r j c a d b e).symm)
  let H := highRows A q
  let L := lowRows A q
  let r := extra A q H
  have rr : 2*r ≤ q-2 := surplus bin free hq sz nz bad
  have tr : (H.card : ℤ) ≤ r := highSum (T := H) (A := A) (q := q) (Subset.rfl)
  have df := accounting (H := H) (L := L) rfl rfl sz bad (r := r) rfl
  have low (i) (hi : i ∈ L) : deg A i ≤ q := (mem_filter.mp hi).2
  have zr : (L.card : ℤ) ≤ r-1 := by
    have p : ∑ _i ∈ L, (1:ℤ) ≤ ∑ i ∈ L, (q+1-deg A i) := by
      apply sum_le_sum; intro i hi; have := low i hi; omega
    simpa using p.trans df
  have ht : 1 ≤ H.card := by
    by_contra! e
    have z : r = 0 := by unfold r extra; rw [card_eq_zero.mp (show H.card = 0 by omega),sum_empty]
    omega
  let n (j : J) := hit A (univ \ L) j - q + hit A H j
  have p := outsideBudget bin lin sz nz (H := H) (L := L) rfl rfl (r := r) rfl
  have pn : 0 ≤ ∑ j, twice (n j) := sum_nonneg fun j _ => cost (n j)
  have rg := gap q H.card L.card r hq q9 (by omega) tr (by omega) zr rr (pn.trans p)
  have mind (i : I) : q ≤ deg A i := by
    by_contra! lt
    have hi : i ∈ L := mem_filter.mpr ⟨mem_univ _,lt.le⟩
    have d : ∑ x ∈ L, ((1:ℤ) + if x = i then 1 else 0) ≤ ∑ x ∈ L, (q+1-deg A x) := by
      apply sum_le_sum; intro x hx; have := low x hx; split <;> subst_vars <;> omega
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, sum_ite_eq', hi, ite_true] at d
    have := card_pos.mpr ⟨i,hi⟩; omega
  obtain ⟨Y,yl,cv,sv⟩ := saving bin lin dual hq nz (H := H) (L := L) rfl rfl ht (by omega) mind (by omega)
  let a := hit A Y
  let b (j : J) := hit A univ j - q
  let k := hit A H
  have ub : (q-1)*r-H.card ≤ ∑ j, k j * (-b j) := by
    have c := localCount bin lin (subset_univ H)
    rw [card_univ,sz] at c
    have e (j : J) : k j * (-b j) = (q-1)*k j - k j * (hit A univ j - 1) := by unfold b; ring
    simp only [e, sum_sub_distrib, ← mul_sum, k, totalHit, r, extra, sum_const, nsmul_eq_mul]
    linarith only [c]
  have vb : ∑ j, (a j * (1-k j)-b j) ≤ (L.card : ℤ)*(q-H.card)-2 := by
    have d : 2 ≤ ∑ j, b j := by
      unfold b; rw [sum_sub_distrib, totalHit, sum_const, nsmul_eq_mul,card_univ,nz]
      linarith only [bad]
    rw [sum_sub_distrib]; exact sub_le_sub sv d
  have wb : ∑ j, twice (k j) ≤ twice H.card := pairBudget bin lin H
  have per (j : J) : k j+a j ≤ q+b j ∧ n j ≤ b j-a j+k j := by
    have hsub : H ⊆ univ \ L := by
      intro i hi; have : q+2 ≤ deg A i := (mem_filter.mp hi).2
      exact mem_sdiff.mpr ⟨mem_univ _,fun m => by have := low i m; omega⟩
    have nn : ∀ i ∈ (univ : Finset I), 0 ≤ A i j := fun i _ => by
      rcases bin i j with e|e <;> simp [e]
    have x : a j ≤ hit A L j := sum_le_sum_of_subset_of_nonneg yl fun i _ _ => nn i (mem_univ _)
    have y : k j ≤ hit A (univ \ L) j := sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => nn i (mem_univ _)
    have t : hit A (univ \ L) j + hit A L j = hit A univ j := sum_sdiff (subset_univ L)
    change _ ∧ hit A (univ \ L) j - q + k j ≤ _
    unfold b; omega
  apply clash q H.card L.card r _ _ _ _ hq q9 (by omega) tr (by omega) zr rr rg ub vb wb p
  · intro two
    have g := sum_le_sum (s := univ) fun j _ => overlap2 q (k j) (a j) (b j)
      (hits bin H j).1 ((hits bin H j).2.trans two) (cv j) (per j).1
    simpa only [sum_add_distrib,← mul_sum] using g
  · have three : (H.card : ℤ) ≤ 3 := by omega
    have g := sum_le_sum (s := univ) fun j _ => overlap3 (k j) (a j) (b j) (n j)
      (hits bin H j).1 ((hits bin H j).2.trans three) (cv j) (per j).2
    simpa only [sum_add_distrib,← mul_sum] using g

#print axioms smallOrders

/-- The scalar hypotheses of `clash`, except for the upper cutoff on q, are
    jointly feasible for *every* q ≥ 10. This is not a matrix construction. -/
theorem scalarBoundary (q : ℤ) (hq : 10 ≤ q) :
    ∃ t z r u v w p : ℤ, 1 ≤ t ∧ t ≤ r ∧ 0 ≤ z ∧ z ≤ r-1 ∧ 2*r ≤ q-2 ∧
      (r = 3 → z = 2) ∧ (q-1)*r-t ≤ u ∧ v ≤ z*(q-t)-2 ∧ w ≤ twice t ∧ 0 ≤ p ∧
      p ≤ q*(q-3)+twice (t-z+1)-2*(q-1)*r-2*q*(r-1-z) ∧
      (t ≤ 2 → 2*u ≤ 2*v+(q-2)*w) ∧ 6*u ≤ 6*v+8*w+2*p := by
  refine ⟨3,2,3,3*(q-2),2*(q-3)-2,6,twice (7-q)+2*(q-10),?_⟩
  have a := cost (7-q)
  have b := mul_nonneg (show 0 ≤ q-10 by omega) (show 0 ≤ q-4 by omega)
  unfold twice
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,le_rfl,
    by norm_num,by linarith only [a,hq],by linarith only [hq],fun e => by omega,?_⟩
  linarith only [b]

#print axioms scalarBoundary
end DHS

end
