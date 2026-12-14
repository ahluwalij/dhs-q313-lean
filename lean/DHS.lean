module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-! An incidence bound for order five. No SAT, native evaluation, or graph census.
    The two codegree conditions are just the row and column versions of no rectangle. -/
namespace DHS
open Finset
set_option maxHeartbeats 1000000

variable {I J : Type} [Fintype I] [Fintype J]

def Binary (A : I → J → ℤ) : Prop := ∀ i j, A i j = 0 ∨ A i j = 1

def LinearRows (A : I → J → ℤ) : Prop :=
  ∀ i r, i ≠ r → ∑ j, A i j * A r j ≤ 1

def deg (A : I → J → ℤ) (i : I) : ℤ := ∑ j, A i j

def hit (A : I → J → ℤ) (S : Finset I) (j : J) : ℤ := ∑ i ∈ S, A i j

lemma cost (x : ℤ) : 0 ≤ x * (x-1) := by
  rcases le_or_gt x 0 with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg (by omega) (by omega)

omit [Fintype I] in
lemma neighborhood {A : I → J → ℤ} (bin : Binary A) (lin : LinearRows A)
    (S : Finset I) {i : I} (hi : i ∈ S) :
    ∑ j, A i j * (hit A S j - 1) ≤ (S.card : ℤ) - 1 := by
  classical
  have h : ∑ r ∈ S, ∑ j, A i j * A r j ≤ ∑ r ∈ S, (if r = i then deg A i else 1) := by
    apply sum_le_sum
    intro r _
    by_cases e : r = i
    · subst r
      rw [ite_eq_left rfl]
      exact sum_le_sum fun j _ => by rcases bin i j with b|b <;> simp [b]
    · rw [ite_eq_right e]; exact lin i r (Ne.symm e)
  have rhs : ∑ r ∈ S, (if r = i then deg A i else 1) = (S.card : ℤ) + (deg A i - 1) := by
    calc
      _ = ∑ r ∈ S, ((1:ℤ) + if r = i then (deg A i - 1) else 0) := by
        apply sum_congr rfl; intro r _; split <;> omega
      _ = _ := by simp [sum_add_distrib, hi]
  rw [rhs, sum_comm] at h
  simp only [hit, mul_sub, mul_one, mul_sum, sum_sub_distrib]
  unfold deg at h
  linarith

omit [Fintype I] in
lemma pairBudget {A : I → J → ℤ} (bin : Binary A) (lin : LinearRows A) (S : Finset I) :
    ∑ j, hit A S j * (hit A S j - 1) ≤ (S.card : ℤ) * (S.card - 1 : ℤ) := by
  have h := sum_le_sum (s := S) fun i hi => neighborhood bin lin S hi
  rw [sum_comm] at h
  simp only [← sum_mul, sum_const, nsmul_eq_mul] at h
  exact h

-- If the marked row r misses column c, its incidences force additional misses.
lemma outside {A : I → J → ℤ} (bin : Binary A) (lin : LinearRows A)
    (dual : LinearRows (fun j i => A i j)) {r : I} {c : J} (hr : A r c = 0) :
    (∑ i, A i c * (deg A i - 1)) + deg A r ≤
      (Fintype.card J : ℤ) - 1 + hit A univ c := by
  classical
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
  have p : ∑ j, u j * A r j ≤ hit A univ c := by
    simp only [u, sum_mul, mul_assoc]
    rw [sum_comm]
    apply sum_le_sum; intro i _
    rw [← mul_sum]
    by_cases e : i = r
    · subst i; simp [hr]
    · have hx := lin i r e
      rcases bin i c with b|b <;> simp [b, hx]
  have su : ∑ j, u j = ∑ i, A i c * deg A i := by
    unfold u deg; rw [sum_comm]; simp only [mul_sum]
  rw [sum_sub_distrib, sum_add_distrib, su] at h
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
    sum_ite_eq', mem_univ, ite_true] at h
  simp only [mul_sub, mul_one, sum_sub_distrib, deg, hit] at *
  linarith

-- Each selected high row consumes at least three units of column deficit.
lemma charge {A : I → J → ℤ} (bin : Binary A) (lin : LinearRows A)
    (sz : Fintype.card I = 26) (T : Finset I) (d : ℤ) (hd : ∀ i ∈ T, d ≤ deg A i) :
    (T.card : ℤ) * (4*d - 25) ≤ ∑ j, hit A T j * (5 - hit A univ j) := by
  have h : ∑ _i ∈ T, (4*d - 25) ≤ ∑ i ∈ T, ∑ j, A i j * (5 - hit A univ j) := by
    apply sum_le_sum; intro i hi
    have n := neighborhood bin lin univ (mem_univ i)
    rw [card_univ, sz] at n
    norm_num at n
    have l := hd i hi
    unfold deg at l
    simp only [mul_sub, mul_one, sum_sub_distrib, ← sum_mul] at n ⊢
    linarith
  rw [sum_comm] at h
  simp only [sum_const, nsmul_eq_mul, ← sum_mul] at h
  exact h

-- The weighted pair inequality. Using twice the binomial avoids division.
lemma shared {A : I → J → ℤ} (bin : Binary A) (lin : LinearRows A)
    (sz : Fintype.card I = 26) (T : Finset I) (d : ℤ) (hd : ∀ i ∈ T, d ≤ deg A i)
    (budget : ∑ j, (hit A univ j - 5) * (hit A univ j - 6) ≤ 10) :
    2 * ((T.card : ℤ) * (4*d - 25)) ≤ 10 + (T.card : ℤ) * (T.card - 1 : ℤ) := by
  have h : ∑ j, 2 * (hit A T j * (5 - hit A univ j)) ≤
      ∑ j, ((hit A univ j - 5) * (hit A univ j - 6) + hit A T j * (hit A T j - 1)) := by
    apply sum_le_sum; intro j _
    linarith only [cost (hit A univ j - 5 + hit A T j)]
  rw [← mul_sum, sum_add_distrib] at h
  linarith only [h, charge bin lin sz T d hd, budget, pairBudget bin lin T]

-- A column of size above five must meet a row below six. We count
-- with multiplicity via the row loss. The outside case needs linearity.
lemma full {A : I → J → ℤ} (bin : Binary A) (lin : LinearRows A)
    (dual : LinearRows (fun j i => A i j)) (nz : Fintype.card J = 31)
    (loss : I → ℤ) (hl : ∀ i, 0 ≤ loss i) (lo : ∀ i, 6 - deg A i ≤ loss i)
    (r : I) (hr : deg A r = 7) (c : J) :
    hit A univ c - 5 ≤ ∑ i, A i c * loss i := by
  classical
  have dn := neighborhood (A := fun j i => A i j) (fun j i => bin i j) dual univ (mem_univ c)
  change ∑ i, A i c * (deg A i - 1) ≤ ((univ : Finset J).card : ℤ) - 1 at dn
  rw [card_univ, nz] at dn
  norm_num at dn
  have nn : 0 ≤ ∑ i, A i c * loss i := sum_nonneg fun i _ => by
    rcases bin i c with h|h <;> simp [h, hl i]
  have h : ∑ i, (5*A i c + if i = r then A i c else 0) ≤
      ∑ i, (A i c * (deg A i - 1) + A i c * loss i) := by
    apply sum_le_sum; intro i _
    have t := lo i
    by_cases e : i = r
    · subst i; rcases bin r c with b|b <;> simp [b, hr]
      have := hl r
      omega
    · rcases bin i c with b|b <;> simp [e,b]
      omega
  simp only [sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true] at h
  unfold hit
  rcases bin r c with b|b
  · have t := outside bin lin dual b
    rw [hr, nz] at t
    norm_num [hit] at t
    omega
  · omega

/-- Every rectangle-free 26 × 31 binary matrix has at most 156 ones. -/
theorem upper (A : I → J → ℤ) (sz : Fintype.card I = 26) (nz : Fintype.card J = 31)
    (bin : Binary A) (lin : LinearRows A) (dual : LinearRows (fun j i => A i j)) :
    ∑ i, deg A i ≤ 156 := by
  classical
  by_contra! bad
  have total : ∑ j, hit A univ j = ∑ i, deg A i := by unfold hit deg; rw [sum_comm]
  have budget : ∑ j, (hit A univ j - 5) * (hit A univ j - 6) ≤ 10 := by
    have p := pairBudget bin lin univ
    rw [card_univ, sz] at p
    norm_num at p
    have e (x : ℤ) : (x-5)*(x-6) = x*(x-1) - 10*x + 30 := by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
      nsmul_eq_mul, card_univ, nz, total]
    norm_num
    omega
  have maxd (i : I) : deg A i ≤ 7 := by
    have h := shared bin lin sz {i} (deg A i) (by simp) budget
    simp at h
    omega
  let H := univ.filter (fun i => deg A i = 7)
  have high (i : I) : i ∈ H ↔ deg A i = 7 := by simp [H]
  have small : H.card ≤ 2 := by
    by_contra! h
    obtain ⟨S, hs, he⟩ := exists_subset_card_eq (show 3 ≤ H.card by omega)
    have k := shared bin lin sz S 7 (fun i hi => ((high i).mp (hs hi)).ge) budget
    norm_num [he] at k
  let loss (i : I) := 6 + (if i ∈ H then (1:ℤ) else 0) - deg A i
  have lossnn (i : I) : 0 ≤ loss i := by
    have := maxd i
    simp only [loss, high]; split <;> omega
  have low (i : I) : 6 - deg A i ≤ loss i := by unfold loss; split <;> omega
  have lossSum : ∑ i, loss i = 156 + H.card - ∑ i, deg A i := by
    have e : (∑ i, if i ∈ H then (1:ℤ) else 0) = H.card := by
      rw [sum_ite_mem univ H (fun _ => (1:ℤ))]; simp
    simp only [loss, sum_sub_distrib, sum_add_distrib, e, sum_const, nsmul_eq_mul,
      card_univ, sz]; norm_num
  have pos : 0 < H.card := by
    have := sum_nonneg (s := univ) fun i _ => lossnn i
    omega
  obtain ⟨r,hr⟩ := card_pos.mp pos
  let L (j : J) := ∑ i, A i j * loss i
  have colL (j : J) : hit A univ j - 5 ≤ L j := full bin lin dual nz loss lossnn low r ((high r).mp hr) j
  have Lnn (j : J) : 0 ≤ L j := sum_nonneg fun i _ => by
    rcases bin i j with h|h <;> simp [h, lossnn i]
  have sumL : ∑ j, L j ≤ 5 * ∑ i, loss i := by
    unfold L
    rw [sum_comm, mul_sum]
    apply sum_le_sum; intro i _
    rw [← sum_mul]
    change deg A i * loss i ≤ _
    by_cases e : deg A i ≤ 5
    · exact mul_le_mul_of_nonneg_right e (lossnn i)
    · have : loss i = 0 := by
        have := maxd i
        simp only [loss, high]; split <;> omega
      simp [this]
  have lowerB (j : J) : 3 ≤ hit A univ j := by
    have p := single_le_sum (f := fun c => (hit A univ c - 5) * (hit A univ c - 6))
      (fun c _ => by linarith only [cost (hit A univ c - 5)]) (mem_univ j)
    by_contra! a
    have b : 12 ≤ (5 - hit A univ j) * (6 - hit A univ j) := by
      exact mul_le_mul (show (3:ℤ) ≤ 5 - hit A univ j by omega)
        (show (4:ℤ) ≤ 6 - hit A univ j by omega) (by decide) (by omega)
    linarith only [p, b, budget]
  have overlap (j : J) : hit A H j * (5 - hit A univ j) ≤
      L j - (hit A univ j - 5) + hit A H j * (hit A H j - 1) := by
    have c := colL j
    have n := Lnn j
    have b := lowerB j
    have l : 0 ≤ hit A H j := sum_nonneg fun i _ => by rcases bin i j with e|e <;> simp [e]
    have k : hit A H j ≤ 2 := by
      have g : hit A H j ≤ ∑ _i ∈ H, (1:ℤ) := sum_le_sum fun i _ => by
        rcases bin i j with e|e <;> simp [e]
      simp at g; omega
    have cases : hit A H j = 0 ∨ hit A H j = 1 ∨ hit A H j = 2 := by omega
    rcases cases with e|e|e <;> rw [e] <;> linarith
  have lhs := charge bin lin sz H 7 (fun i hi => ((high i).mp hi).ge)
  have p := pairBudget bin lin H
  have rhs := sum_le_sum (s := univ) (fun j _ => overlap j)
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, total, sum_const, card_univ, nz,
    nsmul_eq_mul] at rhs
  have cases : H.card = 1 ∨ H.card = 2 := by omega
  rcases cases with e|e <;> rw [e] at p lhs lossSum <;> norm_num at p lhs rhs lossSum <;> omega

def NoRectangle (A : I → J → ℤ) : Prop :=
  ∀ i r j c, A i j = 1 → A i c = 1 → A r j = 1 → A r c = 1 → i = r ∨ j = c

omit [Fintype I] in
lemma rows {A : I → J → ℤ} (bin : Binary A) (free : NoRectangle A) : LinearRows A := by
  classical
  intro i r ne
  let T := univ.filter (fun j => A i j = 1 ∧ A r j = 1)
  have c : T.card ≤ 1 := by
    apply card_le_one.mpr
    intro j hj k hk
    obtain ⟨_,j1,j2⟩ := mem_filter.mp hj
    obtain ⟨_,k1,k2⟩ := mem_filter.mp hk
    exact (free i r j k j1 k1 j2 k2).resolve_left ne
  calc
    _ = ∑ _j ∈ T, (1:ℤ) := by
      unfold T; rw [sum_filter]; apply sum_congr rfl; intro j _
      rcases bin i j with x|x <;> rcases bin r j with y|y <;> simp [x,y]
    _ ≤ 1 := by simp; omega

-- Extend to all larger row sets, removing a row of weight ≤ 6 whenever possible.
omit [Fintype I] in
lemma strip {A : I → J → ℤ} (bin : Binary A) (free : NoRectangle A)
    (nz : Fintype.card J = 31) (S : Finset I) (size : 26 ≤ S.card) :
    ∑ i ∈ S, deg A i ≤ 6 * (S.card : ℤ) := by
  classical
  have base (T : Finset I) (ht : T.card = 26) : ∑ i ∈ T, deg A i ≤ 156 := by
    let M (i : ↥T) := A i.val
    have b : Binary M := fun i j => bin i.val j
    have f : NoRectangle M := fun i r j c a d e g =>
      (free i.val r.val j c a d e g).imp_left Subtype.ext
    have fd : NoRectangle (fun j i => M i j) := fun j c i r a d e g =>
      (f i r j c a e d g).symm
    rw [sum_subtype T (p := fun x => x ∈ T) (fun _ => Iff.rfl) (deg A)]
    exact upper M (by simpa using ht) nz b (rows b f) (rows (fun j i => b i j) fd)
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.card = 26
    · have := base S hs; omega
    by_cases h : ∃ i ∈ S, deg A i ≤ 6
    · obtain ⟨i, hi, hdi⟩ := h
      have he := card_erase_of_mem hi
      have := ih (S.erase i) (erase_ssubset hi) (by omega)
      rw [← sum_erase_add S (deg A) hi]; omega
    · obtain ⟨T,ht,hc⟩ := exists_subset_card_eq size
      have p : ∑ _i ∈ T, (7:ℤ) ≤ ∑ i ∈ T, deg A i := by
        apply sum_le_sum; intro i hi
        have : ¬ deg A i ≤ 6 := fun le => h ⟨i,ht hi,le⟩
        omega
      norm_num [hc] at p
      have := base T hc
      omega

-- Cyclic development of {0,1,3,8,12,18}. Only six offsets are enumerated.
def off (a : Fin 6) : ℕ := match a.val with
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 8 | 4 => 12 | _ => 18

lemma distinct : ∀ a b : Fin 6, off a = off b → a = b := by decide +kernel
lemma bound : ∀ a : Fin 6, off a < 31 := by decide +kernel
lemma sidon : ∀ a b c d : Fin 6, a ≠ b →
    (off a + 31 - off b) % 31 = (off c + 31 - off d) % 31 → a = c := by
  decide +kernel

variable {t : ℕ}
def shift (i : Fin t) (a : Fin 6) : Fin 31 := ⟨(i.val + off a) % 31, by omega⟩
def block (i : Fin t) := univ.image (shift i)
def plane (i : Fin t) (j : Fin 31) : ℤ := if j ∈ block i then 1 else 0

lemma weight (i : Fin t) : deg plane i = 6 := by
  have inj : Function.Injective (shift i) := by
    intro a b h
    have x := congrArg Fin.val h
    change (i.val + off a) % 31 = (i.val + off b) % 31 at x
    have := bound a; have := bound b
    apply distinct; omega
  have c : (block i).card = 6 := by simp [block, card_image_of_injective _ inj]
  unfold deg plane
  rw [sum_ite_mem univ (block i) (fun _ => (1:ℤ))]
  simp [c]

lemma planeFree (le : t ≤ 31) : NoRectangle (plane (t := t)) := by
  have mem (i : Fin t) (j : Fin 31) (h : plane i j = 1) : ∃ a, shift i a = j := by
    simpa [plane, block] using h
  intro i r j k ij ik rj rk
  obtain ⟨a,ha⟩ := mem i j ij
  obtain ⟨b,hb⟩ := mem i k ik
  obtain ⟨c,hc⟩ := mem r j rj
  obtain ⟨d,hd⟩ := mem r k rk
  by_cases h : a = b
  · subst b; exact Or.inr (ha.symm.trans hb)
  left
  have e := congrArg Fin.val (ha.trans hc.symm)
  have f := congrArg Fin.val (hb.trans hd.symm)
  simp only [shift] at e f
  have ba := bound a; have bb := bound b; have bc := bound c; have bd := bound d
  have g := sidon a b c d h (by omega)
  subst c; apply Fin.ext; omega

/-- Sharp value with explicit binary-matrix and no-rectangle hypotheses. -/
theorem exact_strip (t : ℕ) (lo : 26 ≤ t) (hi : t ≤ 31) :
    (∀ A : Fin t → Fin 31 → ℤ, Binary A → NoRectangle A → (∑ i, deg A i) ≤ 6*t) ∧
    (∃ A : Fin t → Fin 31 → ℤ, Binary A ∧ NoRectangle A ∧ (∑ i, deg A i) = 6*t) := by
  constructor
  · intro A b f
    simpa using strip b f (Fintype.card_fin 31) univ (by simpa using lo)
  · refine ⟨plane, ?_, planeFree hi, ?_⟩
    · intro i j; unfold plane; split <;> simp
    · simp [weight, mul_comm]

#print axioms upper
#print axioms exact_strip
end DHS

end
