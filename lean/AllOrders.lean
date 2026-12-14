module

public import General

@[expose] public section

/-! Column-local deletion for the near-plane rectangle-free bound. -/
namespace DHS.Near
open Finset
set_option maxHeartbeats 3500000
variable {I J : Type} [Fintype I] [Fintype J] {A : I → J → ℤ} {q : ℤ}

-- Net row surplus on one column, and column intersections on the retained rows.
def net (A : I → J → ℤ) (q : ℤ) (S : Finset I) (c : J) :=
  ∑ i ∈ S, A i c * (deg A i - (q+1))

def joint (A : I → J → ℤ) (S : Finset I) (c j : J) := ∑ i ∈ S, A i c * A i j

def core (A : I → J → ℤ) (q : ℤ) := univ.filter fun i => q+1 ≤ deg A i

def exceptional (A : I → J → ℤ) (q : ℤ) :=
  univ.filter fun c => hit A univ c = q+1 ∧ net A q univ c = -1

lemma fullDefect (bin : Binary A) (lin : LinearRows A) (dual : LinearRows (fun j i => A i j))
    (hq : 5 ≤ q) (sz : (Fintype.card I : ℤ) = q*q+1) (nz : (Fintype.card J : ℤ) = q*q+q+1)
    (bad : q*(q*q+q+1)+2 ≤ ∑ i, deg A i)
    (loss : ∑ i ∈ lowRows A q, (q+1-deg A i) ≤ q-1) (c : J) :
    hit A univ c ≤ q+1 ∧ (hit A univ c = q+1 → net A q univ c ≤ -1) ∧
    hit A (core A q) c ≤ q := by
  have u : (∑ i, A i c * (deg A i - 1)) = q * hit A univ c + net A q univ c := by
    unfold hit net; rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro i _; ring
  have n := neighborhood (A := fun j i => A i j) (fun j i => bin i j) dual univ (mem_univ c)
  change (∑ i, A i c * (deg A i - 1)) ≤ ((univ : Finset J).card : ℤ) - 1 at n
  rw [card_univ,nz,u] at n
  have lo : -(∑ i ∈ lowRows A q, (q+1-deg A i)) ≤ net A q univ c := by
    unfold lowRows net; rw [sum_filter,← sum_neg_distrib]
    apply sum_le_sum; intro i _; rcases bin i c with b|b <;> rw [b] <;> split <;> simp <;> omega
  have mx : hit A univ c ≤ q+1 := by
    by_contra! h
    have p := mul_le_mul_of_nonneg_left (show q+2 ≤ hit A univ c by omega) (show 0 ≤ q by omega)
    linarith only [p,n,lo,loss]
  have neg (e : hit A univ c = q+1) : net A q univ c ≤ -1 := by
    by_contra! t
    have z : 0 ≤ net A q univ c := by omega
    have off (i : I) (b : A i c = 0) : deg A i ≤ q+1 := by
      have p := outside bin lin dual b
      rw [u,nz,e] at p
      linarith only [p,z]
    have g : ∑ i, (deg A i - (q+1)) ≤ net A q univ c := by
      apply sum_le_sum; intro i _
      rcases bin i c with b|b
      · rw [b,zero_mul]; exact sub_nonpos.mpr (off i b)
      · rw [b,one_mul]
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,sz] at g
    rw [e] at n
    linarith only [g,n,bad]
  refine ⟨mx,neg,?_⟩
  have sub : hit A (core A q) c ≤ hit A univ c := by
    unfold hit core; rw [sum_filter]; apply sum_le_sum; intro i _
    rcases bin i c with b|b <;> rw [b] <;> split <;> omega
  by_contra! t
  have e : hit A univ c = q+1 := by omega
  have eq : hit A (core A q) c = hit A univ c := by omega
  have g : (q+1) * hit A (core A q) c ≤ (q+1) * hit A univ c + net A q univ c := by
    unfold net hit core; rw [sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum; intro i _
    have d : 0 ≤ deg A i := sum_nonneg fun j _ => by rcases bin i j with b|b <;> omega
    rcases bin i c with b|b <;> rw [b] <;> split <;> simp <;> omega
  rw [eq] at g; have := neg e; omega

omit [Fintype I] [Fintype J] in
lemma jointSelf (bin : Binary A) (S : Finset I) (c : J) : joint A S c c = hit A S c := by
  apply sum_congr rfl; intro i _; rcases bin i c with b|b <;> simp [b]

omit [Fintype J] in
lemma jointBound (bin : Binary A) (dual : LinearRows (fun j i => A i j))
    (S : Finset I) {c j : J} (ne : c ≠ j) : 0 ≤ joint A S c j ∧ joint A S c j ≤ 1 := by
  have nn (i) (_ : i ∈ (univ : Finset I)) : 0 ≤ A i c * A i j := by
    rcases bin i c with x|x <;> rcases bin i j with y|y <;> simp [x,y]
  exact ⟨sum_nonneg fun i _ => nn i (mem_univ i),
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i hi _ => nn i hi)).trans (dual c j ne)⟩

-- Delete any low rows not required in S.  The sum of the remaining deficits
-- is at most q times the number deleted, less two.
lemma deficit (nz : (Fintype.card J : ℤ) = q*q+q+1) (bad : q*(q*q+q+1)+2 ≤ ∑ i, deg A i)
    (S : Finset I) (keep : core A q ⊆ S) :
    ∑ j, (q - hit A S j) ≤ q*((Fintype.card I : ℤ)-S.card)-2 := by
  classical
  have d : ∑ i ∈ univ \ S, deg A i ≤ ∑ _i ∈ univ \ S, q := by
    apply sum_le_sum; intro i hi
    by_contra! b
    exact (mem_sdiff.mp hi).2 (keep (mem_filter.mpr ⟨mem_univ _,by omega⟩))
  rw [sum_sdiff_eq_sub (subset_univ S),sum_const,nsmul_eq_mul,
    card_sdiff_of_subset (subset_univ S),card_univ,Nat.cast_sub (card_le_univ S)] at d
  rw [sum_sub_distrib,totalHit,sum_const,nsmul_eq_mul,card_univ,nz]
  linarith only [bad,d]

-- The single local inequality used both before and after removing all lows.
-- A negative deficit matters only on a column disjoint from the chosen one.
lemma localNet (bin : Binary A) (lin : LinearRows A) (dual : LinearRows (fun j i => A i j))
    (sz : (Fintype.card I : ℤ) = q*q+1) (nz : (Fintype.card J : ℤ) = q*q+q+1)
    (bad : q*(q*q+q+1)+2 ≤ ∑ i, deg A i) (S : Finset I) (keep : core A q ⊆ S) (c : J)
    (disj : ∀ j, joint A S c j = 0 → hit A S j ≤ q) :
    (q-1)*net A q S c ≤ q-2 + (q-hit A S c)*
      (q+((Fintype.card I : ℤ)-S.card)-2-(q-hit A S c)) := by
  classical
  let s := (Fintype.card I : ℤ)-S.card
  have need : ∑ i ∈ S, ((s-1)*A i c + (q-1)*(A i c * (deg A i - (q+1)))) ≤
      ∑ i ∈ S, ∑ j, A i c * A i j * (q-hit A S j) := by
    apply sum_le_sum; intro i hi
    rcases bin i c with b|b
    · simp [b]
    simp only [b,one_mul]
    have p := neighborhood bin lin S hi
    simp only [mul_sub,mul_one,sum_sub_distrib,← sum_mul,deg] at p ⊢
    unfold s; rw [sz]; linarith only [p]
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_comm] at need
  simp only [← sum_mul] at need
  change (s-1)*hit A S c + (q-1)*net A q S c ≤ ∑ j, joint A S c j * (q-hit A S j) at need
  have lim : ∑ j, joint A S c j * (q-hit A S j) ≤
      ∑ j, ((q-hit A S j) + if j = c then (hit A S c-1)*(q-hit A S c) else 0) := by
    apply sum_le_sum; intro j _
    by_cases e : j = c
    · subst j; rw [jointSelf bin,ite_eq_left rfl]; linarith
    rw [ite_eq_right e,add_zero]
    have t := jointBound bin dual S (Ne.symm e)
    by_cases h : joint A S c j = 0
    · rw [h,zero_mul]; exact sub_nonneg.mpr (disj j h)
    · rw [show joint A S c j = 1 by omega,one_mul]
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _)] at lim
  unfold s at need
  linarith only [need,lim,deficit nz bad S keep]

-- Keep all points of c, even low ones. Elsewhere keep just the non-low
-- rows. Thus the column itself is unchanged and every disjoint column shrinks
-- to its core. No sign assumption is needed on the intersecting columns.
lemma pointwise [DecidableEq J] (bin : Binary A) (lin : LinearRows A) (dual : LinearRows (fun j i => A i j))
    (hq : 5 ≤ q) (sz : (Fintype.card I : ℤ) = q*q+1) (nz : (Fintype.card J : ℤ) = q*q+q+1)
    (bad : q*(q*q+q+1)+2 ≤ ∑ i, deg A i) (small : (lowRows A q).card ≤ q)
    (shape : ∀ c, hit A univ c ≤ q+1 ∧ (hit A univ c = q+1 → net A q univ c ≤ -1) ∧
      hit A (core A q) c ≤ q) (c : J) :
    net A q univ c - 2*(q-hit A univ c) ≤ if c ∈ exceptional A q then 1 else 0 := by
  classical
  by_cases full : hit A univ c = q+1
  · have n := (shape c).2.1 full
    simp only [exceptional,mem_filter,mem_univ,full,true_and]; split <;> omega
  let S := univ.filter fun i => q+1 ≤ deg A i ∨ A i c = 1
  have keep : core A q ⊆ S := fun i hi => mem_filter.mpr ⟨mem_univ _,.inl (mem_filter.mp hi).2⟩
  have count : (Fintype.card I : ℤ) - S.card ≤ q := by
    have t : univ \ S ⊆ lowRows A q := by
      intro i hi; have h := (mem_sdiff.mp hi).2
      apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
      by_contra! p; exact h (keep (mem_filter.mpr ⟨mem_univ _,by omega⟩))
    have b := card_le_card t
    rw [card_sdiff_of_subset (subset_univ _),card_univ] at b; omega
  have disj (j : J) (miss : joint A S c j = 0) : hit A S j ≤ q := by
    have p : hit A S j ≤ hit A (core A q) j + joint A S c j := by
      unfold hit joint core S; rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
      apply sum_le_sum; intro i _
      rcases bin i c with x|x <;> rcases bin i j with y|y <;>
        simp only [x,y,mul_one,mul_zero] <;> split_ifs <;> omega
    have := (shape j).2.2; omega
  have same : hit A S c = hit A univ c := by
    unfold hit S; rw [sum_filter]; apply sum_congr rfl; intro i _
    rcases bin i c with b|b <;> simp [b]
  have eq : net A q S c = net A q univ c := by
    unfold net S; rw [sum_filter]; apply sum_congr rfl; intro i _
    rcases bin i c with b|b <;> simp [b]
  have p := localNet bin lin dual sz nz bad S keep c disj
  rw [same,eq] at p
  have n := (shape c).1
  have w : 0 ≤ q-hit A univ c := by omega
  have b := mul_le_mul_of_nonneg_left count w
  have t : net A q univ c ≤ 2*(q-hit A univ c) := by
    by_contra! no
    have d := mul_le_mul_of_nonneg_left (show 2*(q-hit A univ c)+1 ≤ net A q univ c by omega)
      (show 0 ≤ q-1 by omega)
    linarith only [p,b,d,sq_nonneg (q-hit A univ c)]
  split <;> omega

-- The global signed sum exceeds the degree of every single row.
lemma numerous [DecidableEq J] (hq : 5 ≤ q) (sz : (Fintype.card I : ℤ) = q*q+1)
    (nz : (Fintype.card J : ℤ) = q*q+q+1) (bad : q*(q*q+q+1)+2 ≤ ∑ i, deg A i)
    (bound : ∀ c, net A q univ c - 2*(q-hit A univ c) ≤ if c ∈ exceptional A q then 1 else 0) :
    2 < (exceptional A q).card ∧ ∀ i, deg A i < ((exceptional A q).card : ℤ) := by
  classical
  have e : ∑ c, net A q univ c = (q+1)*((∑ i, deg A i) - (q*q+1)*(q+1)) +
      ∑ i, (deg A i - (q+1))^2 := by
    have p : ∑ i, (deg A i - (q+1)) = (∑ i, deg A i) - (q*q+1)*(q+1) := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,sz]
    unfold net; rw [sum_comm,← p,mul_sum,← sum_add_distrib]
    apply sum_congr rfl; intro i _; rw [← sum_mul]; unfold deg; ring
  have big := sum_le_sum (s := univ) fun c _ => bound c
  rw [sum_sub_distrib,e,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,nz,
    totalHit,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one] at big
  have b := mul_le_mul_of_nonneg_left bad (show 0 ≤ q+1 by omega)
  have p : q+5 + (∑ i, (deg A i - (q+1))^2) ≤ ((exceptional A q).card : ℤ) := by
    linarith only [big,b,bad]
  constructor
  · have nn : 0 ≤ ∑ i, (deg A i - (q+1))^2 := sum_nonneg fun _ _ => sq_nonneg _
    omega
  · intro i
    have t : (deg A i - (q+1))^2 ≤ ∑ r, (deg A r - (q+1))^2 :=
      single_le_sum (f := fun r => (deg A r - (q+1))^2) (fun r _ => sq_nonneg _) (mem_univ i)
    linarith only [t,p,cost (deg A i - (q+1))]

-- An exceptional column misses exactly one other column. Every outside
-- high point must use this column, and has degree exactly q+2.
lemma partner (bin : Binary A) (lin : LinearRows A) (dual : LinearRows (fun j i => A i j))
    (hq : 5 ≤ q) (nz : (Fintype.card J : ℤ) = q*q+q+1) {c : J} (hc : c ∈ exceptional A q) :
    ∃ d, (∀ j, joint A univ c j = 0 ↔ j = d) ∧
      ∀ i ∈ highRows A q, A i c = 0 → A i d = 1 ∧ deg A i = q+2 := by
  classical
  obtain ⟨dc,r⟩ := (mem_filter.mp hc).2
  let M := univ.filter fun j => joint A univ c j = 0
  have total : ∑ j, joint A univ c j = (q+1)*hit A univ c + net A q univ c := by
    unfold joint hit net; rw [sum_comm,mul_sum,← sum_add_distrib]
    apply sum_congr rfl; intro i _; rw [← mul_sum]; unfold deg; ring
  have u : ∑ j, (joint A univ c j + if j ∈ M then 1 else 0) =
      ∑ j : J, ((1:ℤ) + if j = c then q else 0) := by
    apply sum_congr rfl; intro j _
    simp only [M,mem_filter,mem_univ,true_and]
    by_cases e : j = c
    · subst j; rw [jointSelf bin,dc,ite_eq_left rfl]; split <;> omega
    · have := jointBound bin dual univ (Ne.symm e); rw [ite_eq_right e]; split <;> omega
  rw [sum_add_distrib,total,dc,r,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one,
    sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,card_univ,nz,sum_ite_eq',ite_eq_left (mem_univ _)] at u
  have one : (M.card : ℤ) = 1 := by linarith only [u]
  obtain ⟨d,hd⟩ := card_eq_one.mp (show M.card = 1 by omega)
  have iff (j : J) : joint A univ c j = 0 ↔ j = d := by
    calc
      _ ↔ j ∈ M := by simp [M]
      _ ↔ _ := by rw [hd,mem_singleton]
  refine ⟨d,iff,?_⟩
  intro i hi off
  have l : ∑ j, (A i j - if j = d then A i j else 0) ≤ ∑ j, joint A univ c j * A i j := by
    apply sum_le_sum; intro j _
    by_cases e : j = d
    · rw [ite_eq_left e,(iff j).mpr e,zero_mul,sub_self]
    rw [ite_eq_right e,sub_zero]
    by_cases v : c = j
    · subst j; rw [off,mul_zero]
    have := jointBound bin dual univ v
    rw [show joint A univ c j = 1 by have ne := mt (iff j).mp e; omega,one_mul]
  have b : ∑ j, joint A univ c j * A i j ≤ hit A univ c := by
    simp only [joint,sum_mul,mul_assoc]; rw [sum_comm]
    apply sum_le_sum; intro y _; rw [← mul_sum]
    by_cases e : y = i
    · subst y; simp [off]
    have p := lin y i e
    rcases bin y c with h|h <;> simp [h,p]
  rw [sum_sub_distrib,sum_ite_eq',ite_eq_left (mem_univ _)] at l
  change deg A i - A i d ≤ _ at l
  have g : q+2 ≤ deg A i := (mem_filter.mp hi).2
  rcases bin i d with x|x <;> omega

lemma concentration (bin : Binary A) (lin : LinearRows A) (dual : LinearRows (fun j i => A i j))
    (hq : 5 ≤ q) (nz : (Fintype.card J : ℤ) = q*q+q+1)
    (many : 2 < (exceptional A q).card) (more : ∀ i, deg A i < ((exceptional A q).card : ℤ)) :
    (∀ i ∈ highRows A q, deg A i = q+2) ∧
    ∃ c d, hit A (highRows A q) c ≤ 2 ∧ (∀ i ∈ highRows A q, A i c = 0 → A i d = 1) := by
  classical
  have pairs {c : J} (h : c ∈ exceptional A q) := partner bin lin dual hq nz h
  constructor
  · intro i hi
    obtain ⟨c,hc,off⟩ : ∃ c ∈ exceptional A q, A i c = 0 := by
      by_contra! no
      have p : ∑ j, (if j ∈ exceptional A q then (1:ℤ) else 0) ≤ deg A i := by
        apply sum_le_sum; intro j _
        rcases bin i j with h|h <;> split <;> first | omega | exact False.elim (no j (by assumption) h)
      rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one] at p
      exact (more i).not_ge p
    obtain ⟨_,_,use⟩ := pairs hc
    exact (use i hi off).2
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (exceptional A q).card by omega)
  obtain ⟨d,miss,use⟩ := pairs hc
  obtain ⟨x,hx,cx,dx⟩ : ∃ x ∈ exceptional A q, c ≠ x ∧ d ≠ x := by
    by_contra! no
    have sub : exceptional A q ⊆ {c,d} := by
      intro j hj; simp; by_cases h : c = j
      · exact Or.inl h.symm
      · exact Or.inr (no j hj h).symm
    have sm := card_le_card sub
    have := card_insert_le c ({d} : Finset J); rw [card_singleton] at this; omega
  obtain ⟨y,miss',use'⟩ := pairs hx
  have cy : c ≠ y := by
    intro e
    have j := (miss' c).mpr e
    have sym : joint A univ c x = joint A univ x c := by
      apply sum_congr rfl; intro i _; rw [mul_comm]
    exact dx ((miss x).mp (sym.trans j)).symm
  refine ⟨c,d,?_,fun i hi off => (use i hi off).1⟩
  let H := highRows A q
  have p : hit A H c ≤ joint A H c x + joint A H c y := by
    unfold joint; rw [← sum_add_distrib]; apply sum_le_sum; intro i hi
    rcases bin i x with a|a
    · rw [a,(use' i hi a).1,mul_zero,mul_one,zero_add]
    · rcases bin i c with b|b <;> rcases bin i y with e|e <;> simp [a,b,e]
  exact p.trans (by have := (jointBound bin dual H cx).2; have := (jointBound bin dual H cy).2; omega)

-- Reuse localNet on the fixed non-low core. A core column of size q
-- has no high point; hence the deficit pays for the high support.
lemma support (bin : Binary A) (lin : LinearRows A) (dual : LinearRows (fun j i => A i j))
    (hq : 5 ≤ q) (sz : (Fintype.card I : ℤ) = q*q+1) (nz : (Fintype.card J : ℤ) = q*q+q+1)
    (bad : q*(q*q+q+1)+2 ≤ ∑ i, deg A i) (mx : ∀ j, hit A (core A q) j ≤ q)
    (j : J) (pos : 1 ≤ hit A (highRows A q) j) : 1 ≤ q - hit A (core A q) j := by
  by_contra! no
  have e : hit A (core A q) j = q := by have := mx j; omega
  have p : hit A (highRows A q) j ≤ net A q (core A q) j := by
    unfold hit net highRows core; rw [sum_filter,sum_filter]; apply sum_le_sum; intro i _
    rcases bin i j with b|b <;> simp only [b,zero_mul,one_mul] <;> split_ifs <;> omega
  have charge := localNet bin lin dual sz nz bad (core A q) (Subset.rfl) j (fun c _ => mx c)
  rw [e,sub_self,zero_mul,add_zero] at charge
  have d := mul_le_mul_of_nonneg_left (pos.trans p) (show 0 ≤ q-1 by omega)
  linarith only [charge,d]

-- At most two high rows are off d. Apart from d, every extra incidence
-- above the first can be charged to a pair with one of these two rows.
lemma collisions (bin : Binary A) (lin : LinearRows A) (dual : LinearRows (fun j i => A i j))
    (H : Finset I) {c d : J} (few : hit A H c ≤ 2)
    (cover : ∀ i ∈ H, A i c = 0 → A i d = 1)
    (w : J → ℤ) (nn : ∀ j, 0 ≤ w j) (paid : ∀ j, 1 ≤ hit A H j → 1 ≤ w j) :
    ∑ i ∈ H, deg A i ≤ (∑ j, w j) + 3*(H.card : ℤ) := by
  classical
  let T := H.filter fun i => A i c = 1
  have sub : T ⊆ H := filter_subset _ _
  have tc : (T.card : ℤ) = hit A H c := by
    calc
      _ = ∑ _i ∈ T, (1:ℤ) := by simp
      _ = _ := by
        unfold T hit; rw [sum_filter]; apply sum_congr rfl; intro i _
        rcases bin i c with e|e <;> simp [e]
  have each : ∑ j, hit A H j ≤ ∑ j, (w j + hit A T j * (hit A H j - 1) +
      if j = d then (H.card : ℤ) else 0) := by
    apply sum_le_sum; intro j _
    have l := hits bin H j
    have s := (hits bin T j).1
    have le : hit A T j ≤ hit A H j := by
      apply sum_le_sum_of_subset_of_nonneg sub; intro i _ _
      rcases bin i j with b|b <;> omega
    have n := nn j
    by_cases z : hit A H j = 0
    · rw [z,show hit A T j = 0 by omega,zero_mul,add_zero]; split <;> omega
    have a : 1 ≤ hit A H j := by omega
    have b := paid j a
    have p := mul_nonneg s (show 0 ≤ hit A H j-1 by omega)
    by_cases eq : j = d
    · rw [ite_eq_left eq]; omega
    rw [ite_eq_right eq,add_zero]
    have u : hit A H j ≤ hit A T j + joint A H d j := by
      unfold hit joint T; rw [sum_filter,← sum_add_distrib]; apply sum_le_sum; intro i hi
      rcases bin i c with x|x
      · simp [x,cover i hi x]
      · rcases bin i d with y|y <;> rcases bin i j with t|t <;> simp [x,y,t]
    have m := (jointBound bin dual H (Ne.symm eq)).2
    by_cases v : 1 ≤ hit A T j
    · have g := mul_le_mul_of_nonneg_right v (show 0 ≤ hit A H j-1 by omega)
      rw [one_mul] at g; omega
    · omega
  rw [totalHit,sum_add_distrib,sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _)] at each
  have p := localCount bin lin sub
  have t := mul_le_mul_of_nonneg_right (tc.le.trans few) (show 0 ≤ (H.card : ℤ) by omega)
  linarith only [each,p,t,(show 0 ≤ (T.card : ℤ) by omega)]

end DHS.Near

namespace DHS
open Finset Near
variable {I J : Type} [Fintype I] [Fintype J]

/-- Damásdi–Héger–Szőnyi Question 3.13, for every integer order at least five.
    No hypothesis about existence of a projective plane is required. -/
theorem allOrders (A : I → J → ℤ) (bin : Binary A) (free : NoRectangle A)
    (q : ℤ) (hq : 5 ≤ q) (sz : (Fintype.card I : ℤ) = q*q+1)
    (nz : (Fintype.card J : ℤ) = q*q+q+1) : ∑ i, deg A i ≤ q*(q*q+q+1)+1 := by
  classical
  by_contra! more
  have bad : q*(q*q+q+1)+2 ≤ ∑ i, deg A i := by omega
  have lin := rows bin free
  have dual : LinearRows (fun j i => A i j) := rows (fun j i => bin i j)
    (fun j c i r a b d e => (free i r j c a d b e).symm)
  let H := highRows A q
  let L := lowRows A q
  let R := extra A q H
  have rr : 2*R ≤ q-2 := surplus bin free hq sz nz bad
  have loss : ∑ i ∈ L, (q+1-deg A i) ≤ R-1 :=
    accounting (H := H) (L := L) rfl rfl sz bad (r := R) rfl
  have low : (L.card : ℤ) ≤ R-1 := by
    have p : ∑ _i ∈ L, (1:ℤ) ≤ ∑ i ∈ L, (q+1-deg A i) := by
      apply sum_le_sum; intro i hi
      have h : deg A i ≤ q := (mem_filter.mp hi).2; omega
    simpa using p.trans loss
  have shape := fullDefect bin lin dual hq sz nz bad (loss.trans (by omega))
  have bound := pointwise bin lin dual hq sz nz bad (low.trans (by omega)) shape
  obtain ⟨many,larger⟩ := numerous hq sz nz bad bound
  obtain ⟨unit,c,d,few,cover⟩ := concentration bin lin dual hq nz many larger
  have he : (H.card : ℤ) = R := by
    have e : extra A q H = ∑ _i ∈ H, (1:ℤ) := by
      apply sum_congr rfl; intro i hi; rw [unit i hi]; omega
    simp [R,e]
  have eh : ∑ i ∈ H, deg A i = (H.card : ℤ)*(q+2) := by
    rw [sum_congr rfl (g := fun _ => q+2) unit,sum_const,nsmul_eq_mul]
  have mx (j : J) := (shape j).2.2
  let w (j : J) := q-hit A (core A q) j
  have col := collisions bin lin dual H few cover w (fun j => sub_nonneg.mpr (mx j))
    (support bin lin dual hq sz nz bad mx)
  have dc : (Fintype.card I : ℤ)-(core A q).card = L.card := by
    have e : L = univ \ core A q := by
      ext i; simp only [L,lowRows,core,mem_filter,mem_sdiff,mem_univ,true_and]; omega
    rw [e,card_sdiff_of_subset (subset_univ _),card_univ,Nat.cast_sub (card_le_univ _)]
  have b : ∑ j, w j ≤ q*((Fintype.card I : ℤ)-(core A q).card)-2 :=
    deficit nz bad (core A q) (Subset.rfl)
  rw [dc] at b
  rw [eh] at col
  have p := mul_le_mul_of_nonneg_left low (show 0 ≤ q by omega)
  rw [he] at col
  linarith only [p,b,col,rr,hq]

#print axioms Near.localNet
#print axioms Near.concentration
#print axioms allOrders
end DHS

end
