import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_123797__k9

def FM : ℕ := 33554431
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
theorem op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]

inductive Sol (T : ℕ) : ℕ → Set ℕ → Prop
  | done {q : ℕ} {S : Set ℕ} : T ∈ S → Sol T q S
  | un {q : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → Sol T q (insert (a ^^^ FM) S) → Sol T (q + 1) S
  | bi {q : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S →
      Sol T q (insert (op d a b) S) → Sol T (q + 1) S

theorem Sol.mono {T q : ℕ} {S : Set ℕ} (h : Sol T q S) :
    ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Sol T q' S' := by
  induction h with
  | done h => intro q' S' _ hs; exact Sol.done (hs h)
  | un ha _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact Sol.un (hs ha) (ih (by omega) (Set.insert_subset_insert hs))
  | bi ha hb _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact Sol.bi (hs ha) (hs hb) (ih (by omega) (Set.insert_subset_insert hs))

inductive Live (T : ℕ) : ℕ → Finset ℕ → Prop
  | stop : Live T 0 {T}
  | un {k : ℕ} {a : ℕ} {U : Finset ℕ} : Live T k (insert (a ^^^ FM) U) → Live T (k + 1) (insert a U)
  | bi {k : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Live T k (insert (op d a b) U) →
      Live T (k + 1) (insert a (insert b U))

theorem Live.sol {T k : ℕ} {S : Finset ℕ} (h : Live T k S) : Sol T k (S : Set ℕ) := by
  induction h with
  | stop => exact Sol.done (by simp)
  | @un k a U _ ih =>
    refine Sol.un (a := a) (by simp) (ih.mono le_rfl ?_)
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx ⊢
    tauto
  | @bi k d a b U _ _ ih =>
    refine Sol.bi (d := d) (a := a) (b := b) (by simp) (by simp) (ih.mono le_rfl ?_)
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx ⊢
    tauto

theorem Sol.live {T q : ℕ} {S : Set ℕ} (h : Sol T q S) :
    ∃ k ≤ q, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live T k S0 := by
  induction h with
  | @done q S h => exact ⟨0, by omega, {T}, by simpa using h, Live.stop⟩
  | @un q S a ha _ ih =>
    obtain ⟨k, hk, S1, hs, hl⟩ := ih
    by_cases hg : a ^^^ FM ∈ S1
    · refine ⟨k + 1, by omega, insert a (S1.erase (a ^^^ FM)), ?_, Live.un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff, Finset.mem_coe,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
  | @bi q S d a b ha hb _ ih =>
    obtain ⟨k, hk, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab
        have hself : op d a a = a := by cases d <;> simp [op]
        rw [hself] at hs
        exact ⟨k, by omega, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      · refine ⟨k + 1, by omega, insert a (insert b (S1.erase (op d a b))), ?_,
          Live.bi hab (by rwa [Finset.insert_erase hg])⟩
        intro x hx
        simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff, Finset.mem_coe,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | ⟨h1, h2⟩
        · exact ha
        · exact hb
        · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩

theorem FM_bit {p : ℕ} (hp : p < 25) : FM.testBit p = true := by
  interval_cases p <;> decide

theorem Live.sep {T k : ℕ} {S : Finset ℕ} (h : Live T k S) (p q : ℕ) (hp : p < 25) (hq : q < 25) :
    (∀ w ∈ S, w.testBit p = w.testBit q) → T.testBit p = T.testBit q := by
  induction h with
  | stop => intro hw; exact hw T (by simp)
  | @un k a U _ ih =>
    intro hw
    apply ih
    intro w hw'
    rcases Finset.mem_insert.mp hw' with rfl | hU
    · rw [Nat.testBit_xor, Nat.testBit_xor, FM_bit hp, FM_bit hq, hw a (by simp)]
    · exact hw w (by simp [hU])
  | @bi k d a b U _ _ ih =>
    intro hw
    apply ih
    intro w hw'
    rcases Finset.mem_insert.mp hw' with rfl | hU
    · have ha := hw a (by simp)
      have hb := hw b (by simp)
      cases d <;> simp [op, Nat.testBit_and, Nat.testBit_or, ha, hb]
    · exact hw w (by simp [hU])

def NoShort (T k : ℕ) (S : Set ℕ) : Prop := ∀ q < k, ¬ Sol T q S
def Cn (S : Finset ℕ) : Set ℕ := (S : Set ℕ) ∪ {0, FM}
def Msk (w : ℕ) : Prop := w &&& FM = w
def Min (T k : ℕ) (S : Finset ℕ) : Prop := Live T k S ∧ NoShort T k (Cn S) ∧ ∀ w ∈ S, Msk w

theorem Msk.xor {a : ℕ} (h : Msk a) : Msk (a ^^^ FM) := by
  unfold Msk at *
  rw [Nat.and_xor_distrib_right, h, Nat.and_self]

theorem Msk.op {a b : ℕ} (d : Bool) (ha : Msk a) (hb : Msk b) : Msk (op d a b) := by
  unfold Msk at *
  cases d
  · show (a &&& b) &&& FM = a &&& b
    rw [Nat.and_assoc, hb]
  · show (a ||| b) &&& FM = a ||| b
    rw [Nat.and_or_distrib_right, ha, hb]

theorem Min.zero {T : ℕ} {S : Finset ℕ} (h : Min T 0 S) : S = {T} := by
  obtain ⟨hl, _, _⟩ := h
  cases hl
  rfl

theorem Min.step {T k : ℕ} {S : Finset ℕ} (h : Min T (k + 1) S) :
    (∃ a U, S = insert a U ∧ (a ^^^ FM) ∉ Cn S ∧ Min T k (insert (a ^^^ FM) U)) ∨
    (∃ d a b U, a ≠ b ∧ S = insert a (insert b U) ∧ op d a b ∉ Cn S ∧ Min T k (insert (op d a b) U)) := by
  obtain ⟨hl, hn, hm⟩ := h
  cases hl with
  | @un _ a U hl' =>
    left
    have hsub : (↑(insert (a ^^^ FM) U) : Set ℕ) ⊆ insert (a ^^^ FM) (Cn (insert a U)) := by
      intro x hx
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Cn, Set.mem_union] at hx ⊢
      tauto
    have hfresh : (a ^^^ FM) ∉ Cn (insert a U) := by
      intro hin
      have hs : Sol T k (Cn (insert a U)) := hl'.sol.mono le_rfl (by
        intro x hx
        rcases hsub hx with rfl | h'
        · exact hin
        · exact h')
      exact hn k (by omega) hs
    refine ⟨a, U, rfl, hfresh, hl', ?_, ?_⟩
    · intro q hq hs
      have hs' : Sol T q (insert (a ^^^ FM) (Cn (insert a U))) := hs.mono le_rfl (by
        intro x hx
        simp only [Cn, Finset.coe_insert, Set.mem_union, Set.mem_insert_iff, Finset.mem_coe] at hx ⊢
        tauto)
      exact hn (q + 1) (by omega) (Sol.un (a := a) (by simp [Cn]) hs')
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hU
      · exact (hm a (by simp)).xor
      · exact hm w (by simp [hU])
  | @bi _ d a b U hab hl' =>
    right
    have hsub : (↑(insert (op d a b) U) : Set ℕ) ⊆ insert (op d a b) (Cn (insert a (insert b U))) := by
      intro x hx
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Cn, Set.mem_union] at hx ⊢
      tauto
    have hfresh : op d a b ∉ Cn (insert a (insert b U)) := by
      intro hin
      have hs : Sol T k (Cn (insert a (insert b U))) := hl'.sol.mono le_rfl (by
        intro x hx
        rcases hsub hx with rfl | h'
        · exact hin
        · exact h')
      exact hn k (by omega) hs
    refine ⟨d, a, b, U, hab, rfl, hfresh, hl', ?_, ?_⟩
    · intro q hq hs
      have hs' : Sol T q (insert (op d a b) (Cn (insert a (insert b U)))) := hs.mono le_rfl (by
        intro x hx
        simp only [Cn, Finset.coe_insert, Set.mem_union, Set.mem_insert_iff, Finset.mem_coe] at hx ⊢
        tauto)
      exact hn (q + 1) (by omega) (Sol.bi (d := d) (a := a) (b := b) (by simp [Cn]) (by simp [Cn]) hs')
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hU
      · exact Msk.op d (hm a (by simp)) (hm b (by simp))
      · exact hm w (by simp [hU])

theorem Min.card {T : ℕ} : ∀ (k : ℕ) (S : Finset ℕ), Min T k S → S.card ≤ k + 1 := by
  intro k
  induction k with
  | zero =>
    intro S h
    rw [h.zero]
    simp
  | succ k ih =>
    intro S h
    rcases h.step with ⟨a, U, rfl, hf, hmin⟩ | ⟨d, a, b, U, hab, rfl, hf, hmin⟩
    · have hrU : (a ^^^ FM) ∉ U := fun hin => hf (by simp [Cn, hin])
      have h1 := ih _ hmin
      rw [Finset.card_insert_of_notMem hrU] at h1
      have h2 : (insert a U).card ≤ U.card + 1 := Finset.card_insert_le _ _
      omega
    · have hrU : op d a b ∉ U := fun hin => hf (by simp [Cn, hin])
      have h1 := ih _ hmin
      rw [Finset.card_insert_of_notMem hrU] at h1
      have h2 : (insert a (insert b U)).card ≤ (insert b U).card + 1 := Finset.card_insert_le _ _
      have h3 : (insert b U).card ≤ U.card + 1 := Finset.card_insert_le _ _
      omega

theorem Min.mono {T : ℕ} : ∀ (k : ℕ) (S : Finset ℕ), Min T k S → S.card = k + 1 → ∀ p q : ℕ,
    (∀ w ∈ S, w.testBit p = true → w.testBit q = true) → T.testBit p = true → T.testBit q = true := by
  intro k
  induction k with
  | zero =>
    intro S h _ p q hw
    rw [h.zero] at hw
    exact hw T (by simp)
  | succ k ih =>
    intro S h hc p q hw
    rcases h.step with ⟨a, U, rfl, hf, hmin⟩ | ⟨d, a, b, U, hab, rfl, hf, hmin⟩
    · exfalso
      have hrU : (a ^^^ FM) ∉ U := fun hin => hf (by simp [Cn, hin])
      have h1 := Min.card _ _ hmin
      rw [Finset.card_insert_of_notMem hrU] at h1
      have h2 : (insert a U).card ≤ U.card + 1 := Finset.card_insert_le _ _
      omega
    · have hrU : op d a b ∉ U := fun hin => hf (by simp [Cn, hin])
      have h1 := Min.card _ _ hmin
      rw [Finset.card_insert_of_notMem hrU] at h1
      have h2 : (insert a (insert b U)).card ≤ (insert b U).card + 1 := Finset.card_insert_le _ _
      have h3 : (insert b U).card ≤ U.card + 1 := Finset.card_insert_le _ _
      refine ih _ hmin (by rw [Finset.card_insert_of_notMem hrU]; omega) p q ?_
      intro w hw'
      rcases Finset.mem_insert.mp hw' with rfl | hU
      · have ha := hw a (by simp)
        have hb := hw b (by simp)
        cases d
        · simp only [op, Bool.cond_false, Nat.testBit_and, Bool.and_eq_true]
          exact fun ⟨x, y⟩ => ⟨ha x, hb y⟩
        · simp only [op, Bool.cond_true, Nat.testBit_or, Bool.or_eq_true]
          exact fun x => x.elim (fun x => Or.inl (ha x)) (fun y => Or.inr (hb y))
      · exact hw w (by simp [hU])

theorem and_FM_left {b : ℕ} (hb : Msk b) : FM &&& b = b := by rw [Nat.and_comm]; exact hb
theorem or_FM_left {b : ℕ} (hb : Msk b) : FM ||| b = FM := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun x => Nat.testBit x i) hb
  simp only [Nat.testBit_and] at h
  rw [Nat.testBit_or]
  cases hbi : b.testBit i <;> cases hfi : FM.testBit i <;> simp_all

theorem Min.noconst {T : ℕ} (hT0 : T ≠ 0) (hT1 : T ≠ FM) : ∀ (k : ℕ) (S : Finset ℕ), Min T k S →
    (0 : ℕ) ∉ S ∧ FM ∉ S := by
  intro k
  induction k with
  | zero =>
    intro S h
    rw [h.zero]
    simp only [Finset.mem_singleton]
    exact ⟨fun e => hT0 e.symm, fun e => hT1 e.symm⟩
  | succ k ih =>
    intro S h
    have hm := h.2.2
    rcases h.step with ⟨a, U, rfl, hf, hmin⟩ | ⟨d, a, b, U, hab, rfl, hf, hmin⟩
    · have hi := ih _ hmin
      constructor
      · intro h0
        rcases Finset.mem_insert.mp h0 with rfl | hU
        · exact hf (by simp [Cn, FM])
        · exact hi.1 (by simp [hU])
      · intro h0
        rcases Finset.mem_insert.mp h0 with rfl | hU
        · exact hf (by simp [Cn])
        · exact hi.2 (by simp [hU])
    · have hi := ih _ hmin
      have key : ∀ c, (c = 0 ∨ c = FM) → c ∉ insert a (insert b U) := by
        intro c hc h0
        simp only [Finset.mem_insert] at h0
        rcases h0 with rfl | rfl | hU
        · apply hf
          rcases hc with rfl | rfl
          · cases d
            · simp [op, Cn]
            · simp [op, Cn]
          · cases d
            · simp only [op, Bool.cond_false, and_FM_left (hm b (by simp))]; simp [Cn]
            · simp only [op, Bool.cond_true, or_FM_left (hm b (by simp))]; simp [Cn]
        · apply hf
          rw [op_comm]
          rcases hc with rfl | rfl
          · cases d
            · simp [op, Cn]
            · simp [op, Cn]
          · cases d
            · simp only [op, Bool.cond_false, and_FM_left (hm a (by simp))]; simp [Cn]
            · simp only [op, Bool.cond_true, or_FM_left (hm a (by simp))]; simp [Cn]
        · rcases hc with rfl | rfl
          · exact hi.1 (by simp [hU])
          · exact hi.2 (by simp [hU])
      exact ⟨key 0 (Or.inl rfl), key FM (Or.inr rfl)⟩


def Dead (T K : ℕ) (S : Finset ℕ) : Prop := ∀ k ≤ K, ¬ Min T k S

theorem Dead.anti {T K K' : ℕ} {S : Finset ℕ} (h : Dead T K S) (hk : K' ≤ K) : Dead T K' S :=
  fun k hk' => h k (le_trans hk' hk)

def kidsU (ws : List ℕ) (a : ℕ) : List (List ℕ) :=
  if (a ^^^ FM) ∈ ws ∨ (a ^^^ FM) = 0 ∨ (a ^^^ FM) = FM then []
  else [(a ^^^ FM) :: ws.erase a, (a ^^^ FM) :: ws]

def kidsD (ws : List ℕ) (a b : ℕ) (d : Bool) : List (List ℕ) :=
  if op d a b ∈ ws ∨ op d a b = 0 ∨ op d a b = FM then []
  else [op d a b :: (ws.erase a).erase b, op d a b :: ws.erase a, op d a b :: ws.erase b, op d a b :: ws]

def kidsB (ws : List ℕ) (a b : ℕ) : List (List ℕ) := kidsD ws a b false ++ kidsD ws a b true

def allKids (ws : List ℕ) : List (List ℕ) :=
  (ws.flatMap fun a => kidsU ws a) ++
    (ws.flatMap fun a => ws.flatMap fun b => if a < b then kidsB ws a b else [])

theorem toFinset_erase_nd {ws : List ℕ} (hnd : ws.Nodup) (a : ℕ) :
    (ws.erase a).toFinset = ws.toFinset.erase a := by
  ext x
  simp only [List.mem_toFinset, Finset.mem_erase, hnd.mem_erase_iff]

theorem nodup_cons_erase {ws : List ℕ} (hnd : ws.Nodup) {r : ℕ} (hr : r ∉ ws) (a : ℕ) :
    (r :: ws.erase a).Nodup :=
  List.nodup_cons.mpr ⟨fun h => hr (List.mem_of_mem_erase h), hnd.erase a⟩

theorem allKids_nodup {ws : List ℕ} (hnd : ws.Nodup) : ∀ c ∈ allKids ws, c.Nodup := by
  intro c hc
  simp only [allKids, List.mem_append, List.mem_flatMap] at hc
  rcases hc with ⟨a, _, hc⟩ | ⟨a, _, b, _, hc⟩
  · unfold kidsU at hc
    split at hc
    · simp at hc
    · rename_i hcond
      push Not at hcond
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact nodup_cons_erase hnd hcond.1 a
      · exact List.nodup_cons.mpr ⟨hcond.1, hnd⟩
  · split at hc
    · simp only [kidsB, List.mem_append] at hc
      have key : ∀ d, c ∈ kidsD ws a b d → c.Nodup := by
        intro d hd
        unfold kidsD at hd
        split at hd
        · simp at hd
        · rename_i hcond
          push Not at hcond
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl
          · exact List.nodup_cons.mpr ⟨fun h => hcond.1 (List.mem_of_mem_erase (List.mem_of_mem_erase h)),
              (hnd.erase a).erase b⟩
          · exact nodup_cons_erase hnd hcond.1 a
          · exact nodup_cons_erase hnd hcond.1 b
          · exact List.nodup_cons.mpr ⟨hcond.1, hnd⟩
      rcases hc with h | h
      · exact key _ h
      · exact key _ h
    · simp at hc

theorem U_cases {S U : Finset ℕ} {x y : ℕ} (h : S = insert x (insert y U)) :
    U = (S.erase x).erase y ∨ U = S.erase x ∨ U = S.erase y ∨ U = S := by
  subst h
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
  · right; right; right
    rw [Finset.insert_eq_of_mem hy, Finset.insert_eq_of_mem hx]
  · right; right; left
    ext z
    simp only [Finset.mem_erase, Finset.mem_insert]
    constructor
    · intro hz; exact ⟨fun e => hy (e ▸ hz), Or.inr (Or.inr hz)⟩
    · rintro ⟨hne, rfl | rfl | hz⟩
      · exact hx
      · exact absurd rfl hne
      · exact hz
  · right; left
    ext z
    simp only [Finset.mem_erase, Finset.mem_insert]
    constructor
    · intro hz; exact ⟨fun e => hx (e ▸ hz), Or.inr (Or.inr hz)⟩
    · rintro ⟨hne, rfl | rfl | hz⟩
      · exact absurd rfl hne
      · exact hy
      · exact hz
  · left
    ext z
    simp only [Finset.mem_erase, Finset.mem_insert]
    constructor
    · intro hz; exact ⟨fun e => hy (e ▸ hz), fun e => hx (e ▸ hz), Or.inr (Or.inr hz)⟩
    · rintro ⟨hney, hnex, rfl | rfl | hz⟩
      · exact absurd rfl hnex
      · exact absurd rfl hney
      · exact hz

theorem kidsD_cover {T k : ℕ} {ws : List ℕ} (hnd : ws.Nodup) {a b : ℕ} {d : Bool} {U : Finset ℕ}
    (hS : ws.toFinset = insert a (insert b U)) (hf : op d a b ∉ Cn ws.toFinset)
    (hmin : Min T k (insert (op d a b) U)) : ∃ c ∈ kidsD ws a b d, Min T k c.toFinset := by
  have hcond : ¬ (op d a b ∈ ws ∨ op d a b = 0 ∨ op d a b = FM) := by
    intro h
    apply hf
    simp only [Cn, Set.mem_union, Finset.mem_coe, List.mem_toFinset, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    tauto
  unfold kidsD
  simp only [hcond, ↓reduceIte]
  rcases U_cases hS with h | h | h | h
  · refine ⟨op d a b :: (ws.erase a).erase b, by simp, ?_⟩
    rw [List.toFinset_cons, toFinset_erase_nd (hnd.erase a), toFinset_erase_nd hnd, ← h]
    exact hmin
  · refine ⟨op d a b :: ws.erase a, by simp, ?_⟩
    rw [List.toFinset_cons, toFinset_erase_nd hnd, ← h]
    exact hmin
  · refine ⟨op d a b :: ws.erase b, by simp, ?_⟩
    rw [List.toFinset_cons, toFinset_erase_nd hnd, ← h]
    exact hmin
  · refine ⟨op d a b :: ws, by simp, ?_⟩
    rw [List.toFinset_cons, ← h]
    exact hmin

theorem allKids_cover {T k : ℕ} {ws : List ℕ} (hnd : ws.Nodup) (h : Min T (k + 1) ws.toFinset) :
    ∃ c ∈ allKids ws, Min T k c.toFinset := by
  rcases h.step with ⟨a, U, hS, hf, hmin⟩ | ⟨d, a, b, U, hab, hS, hf, hmin⟩
  · have ha : a ∈ ws := by
      have : a ∈ ws.toFinset := by rw [hS]; simp
      simpa using this
    have hcond : ¬ ((a ^^^ FM) ∈ ws ∨ (a ^^^ FM) = 0 ∨ (a ^^^ FM) = FM) := by
      intro h'
      apply hf
      simp only [Cn, Set.mem_union, Finset.mem_coe, List.mem_toFinset, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      tauto
    have hk : kidsU ws a = [(a ^^^ FM) :: ws.erase a, (a ^^^ FM) :: ws] := by
      unfold kidsU
      simp only [hcond, ↓reduceIte]
    by_cases haU : a ∈ U
    · refine ⟨(a ^^^ FM) :: ws, ?_, ?_⟩
      · simp only [allKids, List.mem_append, List.mem_flatMap]
        exact Or.inl ⟨a, ha, by rw [hk]; simp⟩
      · rw [List.toFinset_cons, hS, Finset.insert_eq_of_mem haU]
        exact hmin
    · refine ⟨(a ^^^ FM) :: ws.erase a, ?_, ?_⟩
      · simp only [allKids, List.mem_append, List.mem_flatMap]
        exact Or.inl ⟨a, ha, by rw [hk]; simp⟩
      · rw [List.toFinset_cons, toFinset_erase_nd hnd, hS, Finset.erase_insert haU]
        exact hmin
  · have ha : a ∈ ws := by
      have : a ∈ ws.toFinset := by rw [hS]; simp
      simpa using this
    have hb : b ∈ ws := by
      have : b ∈ ws.toFinset := by rw [hS]; simp
      simpa using this
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · obtain ⟨c, hc, hm⟩ := kidsD_cover hnd hS hf hmin
      refine ⟨c, ?_, hm⟩
      simp only [allKids, List.mem_append, List.mem_flatMap]
      refine Or.inr ⟨a, ha, b, hb, ?_⟩
      simp only [hlt, ↓reduceIte, kidsB, List.mem_append]
      cases d
      · exact Or.inl hc
      · exact Or.inr hc
    · have hS' : ws.toFinset = insert b (insert a U) := by rw [hS, Finset.insert_comm]
      rw [op_comm] at hf hmin
      obtain ⟨c, hc, hm⟩ := kidsD_cover hnd hS' hf hmin
      refine ⟨c, ?_, hm⟩
      simp only [allKids, List.mem_append, List.mem_flatMap]
      refine Or.inr ⟨b, hb, a, ha, ?_⟩
      simp only [hlt, ↓reduceIte, kidsB, List.mem_append]
      cases d
      · exact Or.inl hc
      · exact Or.inr hc

def okKid (T : ℕ) (proved : List (ℕ × List ℕ)) (k : ℕ) (c : List ℕ) (ann : ℕ) : Bool :=
  if ann < 625 then
    (T.testBit (ann / 25) != T.testBit (ann % 25)) &&
      c.all (fun w => w.testBit (ann / 25) == w.testBit (ann % 25))
  else if ann < 1250 then
    (c.length == k + 1) && T.testBit ((ann - 625) / 25) && !T.testBit ((ann - 625) % 25) &&
      c.all (fun w => !w.testBit ((ann - 625) / 25) || w.testBit ((ann - 625) % 25))
  else if ann = 1250 then (k == 0) && c.any (fun w => w != T)
  else
    match proved[ann - 1251]? with
    | some e => decide (k ≤ e.1) && (c.length == e.2.length) && c.all (fun w => e.2.contains w)
    | none => false

def Inv (T : ℕ) (proved : List (ℕ × List ℕ)) : Prop :=
  ∀ e ∈ proved, e.2.Nodup ∧ Dead T e.1 e.2.toFinset

theorem okKid_sound {T : ℕ} {proved : List (ℕ × List ℕ)} (hI : Inv T proved) {k : ℕ} {c : List ℕ}
    (hnd : c.Nodup) {ann : ℕ} (h : okKid T proved k c ann = true) : Dead T k c.toFinset := by
  unfold okKid at h
  split at h
  · rename_i hlt
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, beq_iff_eq] at h
    intro k' _ hmin
    exact h.1 (hmin.1.sep _ _ (by omega) (by omega) (fun w hw => h.2 w (by simpa using hw)))
  · split at h
    · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨⟨hlen, hp⟩, hq⟩, hall⟩ := h
      intro k' hk' hmin
      have hcard : c.toFinset.card = k + 1 := by rw [List.toFinset_card_of_nodup hnd, hlen]
      have hc' := Min.card _ _ hmin
      have hkk : k' = k := by omega
      subst hkk
      have := Min.mono _ _ hmin hcard _ _ (fun w hw hwp => by
        have := hall w (by simpa using hw)
        rcases this with h1 | h1
        · rw [hwp] at h1; exact absurd h1 (by simp)
        · exact h1) hp
      rw [hq] at this
      exact absurd this (by simp)
    · split at h
      · simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, bne_iff_ne, ne_eq] at h
        obtain ⟨hk0, w, hw, hne⟩ := h
        subst hk0
        intro k' hk' hmin
        have hk0 : k' = 0 := by omega
        subst hk0
        have := hmin.zero
        have hw' : w ∈ c.toFinset := by simpa using hw
        rw [this] at hw'
        exact hne (by simpa using hw')
      · split at h
        · rename_i e he
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
            List.contains_iff_mem] at h
          obtain ⟨⟨hk, hlen⟩, hall⟩ := h
          obtain ⟨hnd', hdead⟩ := hI e (List.mem_of_getElem? he)
          have hsub : c.toFinset ⊆ e.2.toFinset := by
            intro x hx
            simp only [List.mem_toFinset] at hx ⊢
            exact hall x hx
          have heq : c.toFinset = e.2.toFinset :=
            Finset.eq_of_subset_of_card_le hsub (by
              rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hnd', hlen])
          rw [heq]
          exact hdead.anti hk
        · simp at h

def checkKids (T : ℕ) (proved : List (ℕ × List ℕ)) (k : ℕ) : List (List ℕ) → List ℕ → Bool
  | [], _ => true
  | c :: cs, anns =>
    if c.length ≤ k + 1 then
      match anns with
      | a :: as => okKid T proved k c a && checkKids T proved k cs as
      | [] => false
    else checkKids T proved k cs anns

theorem checkKids_sound {T : ℕ} {proved : List (ℕ × List ℕ)} (hI : Inv T proved) {k : ℕ} :
    ∀ (cs : List (List ℕ)) (anns : List ℕ), checkKids T proved k cs anns = true →
      ∀ c ∈ cs, c.Nodup → Dead T k c.toFinset := by
  intro cs
  induction cs with
  | nil => intro _ _ c hc; simp at hc
  | cons c0 cs ih =>
    intro anns h c hc hnd
    unfold checkKids at h
    split at h
    · rename_i hlen
      cases anns with
      | nil => simp at h
      | cons a as =>
        simp only [Bool.and_eq_true] at h
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact okKid_sound hI hnd h.1
        · exact ih as h.2 c hc' hnd
    · rename_i hlen
      rcases List.mem_cons.mp hc with rfl | hc'
      · intro k' hk' hmin
        have := Min.card _ _ hmin
        rw [List.toFinset_card_of_nodup hnd] at this
        omega
      · exact ih anns h c hc' hnd

def nodeOK (T : ℕ) (proved : List (ℕ × List ℕ)) (K : ℕ) (ws : List ℕ) (anns : List ℕ) : Bool :=
  match K with
  | 0 => false
  | k + 1 => decide ws.Nodup && ws.any (fun w => w != T) && checkKids T proved k (allKids ws) anns

theorem nodeOK_sound {T : ℕ} {proved : List (ℕ × List ℕ)} (hI : Inv T proved) {K : ℕ} {ws anns : List ℕ}
    (h : nodeOK T proved K ws anns = true) : ws.Nodup ∧ Dead T K ws.toFinset := by
  cases K with
  | zero => simp [nodeOK] at h
  | succ k =>
    simp only [nodeOK, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨hnd, w, hw, hne⟩, hk⟩ := h
    refine ⟨hnd, ?_⟩
    intro k' hk' hmin
    cases k' with
    | zero =>
      have := hmin.zero
      have hw' : w ∈ ws.toFinset := by simpa using hw
      rw [this] at hw'
      exact hne (by simpa using hw')
    | succ j =>
      obtain ⟨c, hc, hm⟩ := allKids_cover hnd hmin
      exact checkKids_sound hI _ _ hk c hc (allKids_nodup hnd c hc) j (by omega) hm

def verify (T : ℕ) : List (ℕ × List ℕ) → List (ℕ × List ℕ × List ℕ) → Option (List (ℕ × List ℕ))
  | proved, [] => some proved
  | proved, nd :: rest =>
    if nodeOK T proved nd.1 nd.2.1 nd.2.2 then verify T ((nd.1, nd.2.1) :: proved) rest else none

theorem verify_sound {T : ℕ} : ∀ (cert : List (ℕ × List ℕ × List ℕ)) (proved out : List (ℕ × List ℕ)),
    Inv T proved → verify T proved cert = some out → Inv T out := by
  intro cert
  induction cert with
  | nil =>
    intro proved out hI h
    simp only [verify, Option.some.injEq] at h
    exact h ▸ hI
  | cons nd rest ih =>
    intro proved out hI h
    unfold verify at h
    split at h
    · rename_i hok
      refine ih _ out ?_ h
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact nodeOK_sound hI hok
      · exact hI e he'
    · simp at h

def gens : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]

theorem lower {T K : ℕ} (hT0 : T ≠ 0) (hT1 : T ≠ FM) (cert : List (ℕ × List ℕ × List ℕ))
    (out : List (ℕ × List ℕ)) (anns : List ℕ) (hv : verify T [] cert = some out)
    (hr : checkKids T out K gens.sublists anns = true) :
    ∀ q ≤ K, ¬ Sol T q ((gens.toFinset : Set ℕ) ∪ {0, FM}) := by
  intro q hq hs
  have hI : Inv T out := verify_sound cert [] out (by intro e he; simp at he) hv
  have hall : ∀ g ∈ gens, g &&& FM = g := by decide
  have hgn : gens.Nodup := by decide
  classical
  let P : ℕ → Prop := fun n => Sol T n ((gens.toFinset : Set ℕ) ∪ {0, FM})
  have hex : ∃ n, P n := ⟨q, hs⟩
  have hq0 : P (Nat.find hex) := Nat.find_spec hex
  have hle : Nat.find hex ≤ q := Nat.find_min' hex hs
  obtain ⟨k, hk, S0, hsub, hl⟩ := hq0.live
  have hkq : k = Nat.find hex := by
    have : P k := hl.sol.mono le_rfl hsub
    have := Nat.find_min' hex this
    omega
  have hCn : Cn S0 ⊆ (gens.toFinset : Set ℕ) ∪ {0, FM} := by
    intro x hx
    simp only [Cn, Set.mem_union] at hx
    rcases hx with hx | hx
    · exact hsub hx
    · exact Or.inr hx
  have hmin : Min T k S0 := by
    refine ⟨hl, ?_, ?_⟩
    · intro q' hq' hs'
      have : P q' := hs'.mono le_rfl hCn
      have := Nat.find_min' hex this
      omega
    · intro w hw
      have hw' := hsub (Finset.mem_coe.mpr hw)
      simp only [Set.mem_union, Finset.mem_coe, List.mem_toFinset, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hw'
      rcases hw' with hg | rfl | rfl
      · exact hall w hg
      · show (0 : ℕ) &&& FM = 0
        decide
      · show FM &&& FM = FM
        decide
  have hnc := Min.noconst hT0 hT1 k S0 hmin
  have hS0 : S0 = (gens.filter (fun g => g ∈ S0)).toFinset := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro hx
      have hx' := hsub (Finset.mem_coe.mpr hx)
      simp only [Set.mem_union, Finset.mem_coe, List.mem_toFinset, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx'
      rcases hx' with hg | rfl | rfl
      · exact ⟨hg, hx⟩
      · exact absurd hx hnc.1
      · exact absurd hx hnc.2
    · exact fun h => h.2
  have hmem : gens.filter (fun g => g ∈ S0) ∈ gens.sublists :=
    List.mem_sublists.mpr List.filter_sublist
  have hdead := checkKids_sound hI _ _ hr _ hmem (hgn.sublist List.filter_sublist)
  rw [← hS0] at hdead
  exact hdead k (by omega) hmin

open PEqualNP.CircuitLowerBounds

def W (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem W_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)] := by
  simp [W, List.foldl_append]

theorem W_length (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton gs g ih =>
    rw [W_snoc, List.length_append, ih, List.length_append]
    simp
    omega

def inp (p : Fin 25) : List Bool :=
  PEqualNP.Represents.oneEach (n := 5) (m := 5) ⟨p.val / 5, by omega⟩ ⟨p.val % 5, by omega⟩

theorem inp_length (p : Fin 25) : (inp p).length = 10 := by
  simp [inp, PEqualNP.Represents.oneEach]

def wd (gs : List Gate) (i : ℕ) : ℕ := Nat.ofBits (fun p : Fin 25 => (W gs (inp p)).getD i false)

def Sg (gs : List Gate) : Set ℕ :=
  ((gens.toFinset : Set ℕ) ∪ {0, FM}) ∪ {w | ∃ i, i < 10 + gs.length ∧ w = wd gs i}

theorem wd_input : ∀ i < 10, wd [] i ∈ gens := by decide +kernel

theorem ofBits_and (f g : Fin 25 → Bool) :
    Nat.ofBits (fun p => f p && g p) = Nat.ofBits f &&& Nat.ofBits g := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < 25
  · simp [Nat.testBit_ofBits_lt _ _ h, Nat.testBit_and]
  · simp [Nat.testBit_ofBits_ge _ _ (by omega : 25 ≤ i), Nat.testBit_and]

theorem ofBits_or (f g : Fin 25 → Bool) :
    Nat.ofBits (fun p => f p || g p) = Nat.ofBits f ||| Nat.ofBits g := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < 25
  · simp [Nat.testBit_ofBits_lt _ _ h, Nat.testBit_or]
  · simp [Nat.testBit_ofBits_ge _ _ (by omega : 25 ≤ i), Nat.testBit_or]

theorem FM_bit_ge {i : ℕ} (h : 25 ≤ i) : FM.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : FM < 2 ^ 25) (Nat.pow_le_pow_right (by omega) h))

theorem ofBits_not (f : Fin 25 → Bool) : Nat.ofBits (fun p => !f p) = Nat.ofBits f ^^^ FM := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < 25
  · simp [Nat.testBit_ofBits_lt _ _ h, Nat.testBit_xor, FM_bit h]
  · simp [Nat.testBit_ofBits_ge _ _ (by omega : 25 ≤ i), Nat.testBit_xor, FM_bit_ge (by omega : 25 ≤ i)]

theorem ofBits_true : Nat.ofBits (fun _ : Fin 25 => true) = FM := by decide +kernel
theorem ofBits_false : Nat.ofBits (fun _ : Fin 25 => false) = 0 := by decide +kernel

theorem wd_prefix (gs : List Gate) (g : Gate) {i : ℕ} (hi : i < 10 + gs.length) :
    wd (gs ++ [g]) i = wd gs i := by
  unfold wd
  congr 1
  funext p
  rw [W_snoc, List.getD_append _ _ _ _ (by rw [W_length, inp_length]; exact hi)]

theorem wd_new (gs : List Gate) (g : Gate) :
    wd (gs ++ [g]) (10 + gs.length) =
      Nat.ofBits (fun p : Fin 25 => g.op.eval (g.inputs.map fun i => (W gs (inp p)).getD i false)) := by
  unfold wd
  congr 1
  funext p
  rw [W_snoc, List.getD_append_right _ _ _ _ (by rw [W_length, inp_length]), W_length, inp_length]
  simp

theorem step_gate (gs : List Gate) (g : Gate)
    (hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) (hlen : g.inputs.length ≤ 2)
    (hin : ∀ i ∈ g.inputs, i < 10 + gs.length) {T q : ℕ} (h : Sol T q (Sg (gs ++ [g]))) :
    Sol T (q + 1) (Sg gs) := by
  have hsub : Sg (gs ++ [g]) ⊆ insert (wd (gs ++ [g]) (10 + gs.length)) (Sg gs) := by
    intro w hw
    rcases hw with hG | ⟨i, hi, rfl⟩
    · exact Or.inr (Or.inl hG)
    · rw [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < 10 + gs.length
      · exact Or.inr (Or.inr ⟨i, hlt, wd_prefix gs g hlt⟩)
      · have : i = 10 + gs.length := by omega
        subst this
        exact Or.inl rfl
  have hmem : ∀ i, i < 10 + gs.length → wd gs i ∈ Sg gs := fun i hi => Or.inr ⟨i, hi, rfl⟩
  have hFM : FM ∈ Sg gs := Or.inl (Or.inr (by simp))
  have h0 : (0 : ℕ) ∈ Sg gs := Or.inl (Or.inr (by simp))
  have key : wd (gs ++ [g]) (10 + gs.length) ∈ Sg gs ∨
      (∃ a ∈ Sg gs, wd (gs ++ [g]) (10 + gs.length) = a ^^^ FM) ∨
      (∃ d, ∃ a ∈ Sg gs, ∃ b ∈ Sg gs, wd (gs ++ [g]) (10 + gs.length) = op d a b) := by
    rw [wd_new]
    obtain ⟨o, ins⟩ := g
    simp only at hop hlen hin ⊢
    match ins, hlen, hin with
    | [], _, _ =>
      rcases hop with rfl | rfl | rfl
      · left; simp only [GateOp.eval, List.map_nil, List.all_nil]; rw [ofBits_true]; exact hFM
      · left; simp only [GateOp.eval, List.map_nil, List.any_nil]; rw [ofBits_false]; exact h0
      · left; simp only [GateOp.eval, List.map_nil, List.headD_nil, Bool.not_false]; rw [ofBits_true]; exact hFM
    | [i], _, hin =>
      have hi := hin i (by simp)
      rcases hop with rfl | rfl | rfl
      · left
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id, Bool.and_true]
        exact hmem i hi
      · left
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id, Bool.or_false]
        exact hmem i hi
      · right; left
        refine ⟨wd gs i, hmem i hi, ?_⟩
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.headD_cons]
        exact ofBits_not _
    | [i, j], _, hin =>
      have hi := hin i (by simp)
      have hj := hin j (by simp)
      rcases hop with rfl | rfl | rfl
      · right; right
        refine ⟨false, wd gs i, hmem i hi, wd gs j, hmem j hj, ?_⟩
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id, Bool.and_true]
        exact ofBits_and _ _
      · right; right
        refine ⟨true, wd gs i, hmem i hi, wd gs j, hmem j hj, ?_⟩
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id, Bool.or_false]
        exact ofBits_or _ _
      · right; left
        refine ⟨wd gs i, hmem i hi, ?_⟩
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.headD_cons]
        exact ofBits_not _
    | _ :: _ :: _ :: _, hlen, _ => simp at hlen
  have h' := h.mono le_rfl hsub
  rcases key with hk | ⟨a, ha, hk⟩ | ⟨d, a, ha, b, hb, hk⟩
  · rw [Set.insert_eq_of_mem hk] at h'
    exact h'.mono (by omega) (le_refl _)
  · rw [hk] at h'
    exact Sol.un ha h'
  · rw [hk] at h'
    exact Sol.bi ha hb h'

theorem bridge_aux : ∀ gs : List Gate,
    (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) →
    (∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < 10 + j) →
    ∀ (T q : ℕ), Sol T q (Sg gs) → Sol T (q + gs.length) ((gens.toFinset : Set ℕ) ∪ {0, FM}) := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ _ T q h
    refine h.mono (by simp) ?_
    intro w hw
    rcases hw with hG | ⟨i, hi, rfl⟩
    · exact hG
    · exact Or.inl (by simpa using wd_input i (by simpa using hi))
  | append_singleton gs g ih =>
    intro hF hR T q h
    have hF' : ∀ g' ∈ gs, (g'.op = GateOp.and ∨ g'.op = GateOp.or ∨ g'.op = GateOp.not) ∧ g'.inputs.length ≤ 2 :=
      fun g' hg' => hF g' (by simp [hg'])
    have hR' : ∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < 10 + j := by
      intro j hj i hi
      have := hR j (by simp; omega) i (by rwa [List.getD_append _ _ _ _ hj])
      exact this
    have hg := hF g (by simp)
    have hin : ∀ i ∈ g.inputs, i < 10 + gs.length := by
      intro i hi
      have := hR gs.length (by simp) i (by
        rw [List.getD_append_right _ _ _ _ (le_refl _)]
        simpa using hi)
      exact this
    have h1 := step_gate gs g hg.1 hg.2 hin h
    have h2 := ih hF' hR' T (q + 1) h1
    have e : q + (gs ++ [g]).length = q + 1 + gs.length := by simp; omega
    rw [e]
    exact h2

theorem bridge {N : ℕ} (hN : N < 2 ^ 25) (C : Circuit) (hF : PEqualNP.MetaComplexity.FanInTwo C)
    (hR : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C)
    (hRep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit N (5 * i.val + j.val)) C) :
    Sol N C.size ((gens.toFinset : Set ℕ) ∪ {0, FM}) := by
  have hbits : ∀ p : Fin 25, (W C.gates (inp p)).getD C.output false = N.testBit p.val := by
    intro p
    have := hRep ⟨p.val / 5, by omega⟩ ⟨p.val % 5, by omega⟩
    simp only [Circuit.eval, Circuit.wires] at this
    rw [Nat.div_add_mod] at this
    exact this
  have hhigh : ∀ i, 25 ≤ i → N.testBit i = false := fun i hi =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hN (Nat.pow_le_pow_right (by omega) hi))
  have hF' : ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    have := hF g hg
    simpa [Set.mem_insert_iff] using this
  have hR' : ∀ j < C.gates.length, ∀ i ∈ (C.gates.getD j ⟨GateOp.or, []⟩).inputs, i < 10 + j := hR
  by_cases ho : C.output < 10 + C.gates.length
  · have hw : N = wd C.gates C.output := by
      unfold wd
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases h : i < 25
      · rw [Nat.testBit_ofBits_lt _ _ h, hbits ⟨i, h⟩]
      · rw [Nat.testBit_ofBits_ge _ _ (by omega : 25 ≤ i), hhigh i (by omega)]
    have h0 : Sol N 0 (Sg C.gates) := Sol.done (Or.inr ⟨_, ho, hw⟩)
    have := bridge_aux C.gates hF' hR' N 0 h0
    simpa [Circuit.size] using this
  · have hz : N = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.zero_testBit]
      by_cases h : i < 25
      · rw [← hbits ⟨i, h⟩]
        exact List.getD_eq_default _ _ (by rw [W_length, inp_length]; omega)
      · exact hhigh i (by omega)
    exact Sol.done (by rw [hz]; simp)

theorem lower' {T K : ℕ} (hT0 : T ≠ 0) (hT1 : T ≠ FM) (cert : List (ℕ × List ℕ × List ℕ)) (anns : List ℕ)
    (h : (match verify T [] cert with
      | some out => checkKids T out K gens.sublists anns
      | none => false) = true) :
    ∀ q ≤ K, ¬ Sol T q ((gens.toFinset : Set ℕ) ∪ {0, FM}) := by
  cases hv : verify T [] cert with
  | none => rw [hv] at h; simp at h
  | some out => rw [hv] at h; exact lower hT0 hT1 cert out anns hv h


def decA (AD : List ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, x =>
    if x % 16 < 15 then AD.getD (x % 16) 0 :: decA AD n (x / 16)
    else (x / 16 % 65536) :: decA AD n (x / 16 / 65536)

def decW (WD : List ℕ) (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, x => WD.getD (x % B) 0 :: decW WD B n (x / B)

set_option maxRecDepth 1000000 in
def AD : List ℕ := [671, 93, 98, 1017, 692, 796, 10, 1094, 15, 20, 46, 392, 469, 67, 288]

set_option maxRecDepth 1000000 in
def WD : List ℕ := [31, 992, 1023, 1024, 3072, 5120, 8192, 17408, 23552, 31744, 33792, 507375, 912251, 913275, 1015808, 1016832, 1018880, 1024000, 1033216, 1047551, 1047552, 1048575, 1049600, 1081377, 1082401, 1082431, 1083361, 1083391, 1113121, 2065408, 2065441, 2164802, 2164831, 2165730, 2165759, 2165826, 2169922, 2182210, 2186306, 2194498, 2198594, 3115074, 3116098, 3132482, 3144770, 3247203, 3275875, 4164707, 4329604, 4329631, 4330468, 4330495, 4330628, 4332676, 4347012, 4349060, 4357252, 5214340, 5379204, 5412005, 5438629, 6494406, 6495430, 6520006, 8659208, 8659231, 8659944, 8659967, 8660232, 8682760, 9412872, 9740585, 9741609, 10824010, 10845514, 11512138, 12988812, 13008268, 15744495, 16220655, 16236015, 17318416, 17318431, 17318896, 17318911, 17319440, 17326608, 17333776, 17809936, 17810960, 17825296, 18400817, 19483218, 19484242, 19496530, 19909202, 19910226, 21648020, 21649044, 21659284, 24871671, 24895223, 25977624, 29197179, 29205371, 29223803, 29224827, 30438333, 30439357, 31359933, 31368125, 31388605, 31389629, 32472030, 32473054, 32505856, 32506880, 32510976, 32514048, 32523264, 32537599, 32537600, 32538623, 32539648, 32539681, 32573506, 32641156, 32642180, 32658564, 32668804, 32674981, 32776456, 32911756, 33047056, 33048080, 33062416, 33182356, 33183380, 33521664, 33522687, 33522688, 33530879, 33538576, 33553407]

set_option maxRecDepth 1000000 in
def packed : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (7, 7, 0x40301F180E0902, 106, 0x444F04A8F0139F04C5F04A8FE04ACF0412F01A1F04A8F0378F0107F04A8F3B04A8F047AF0209F704A8FC04C8F0416F0257F04A8F04A8F01BFF04AFF0416F023EF0414F0416F01A3F0392F04A8F01BFF304A8F018AF047AF0416F020CF04A8F04A8F015CF70399F0128F03ABF03AEF013AF04AFF0399F0128F0392F0399F0128F0414F03AEF015CF0379F04A8F0108F30399F0128F04A8F03AEF013DF04A8F04A8F270904A8F40036F04AFF0204A8F0A0414F4204A8F04A8F930204A8F4104A8F04A8F6704AFF0414F30416F0399F0),
  (8, 8, 0x40301F180E090100, 140, 0x444F04A8F0139F04C5F04A8FE04ACF0412F01A1F04A8F0378F0107F04A8F3B04A8F047AF0209F704A8FC04C8F0416F0257F04A8F04A8F01BFF04AFF0416F023EF0414F0416F01A3F0392F04A8F01BFF304A8F018AF047AF0416F020CF04A8F04A8F015CF70399F0128F03ABF03AEF013AF04AFF0399F0128F0392F0399F0128F0414F03AEF015CF0379F04A8F0108F30399F0128F04A8F03AEF013DF04A8F04A8F00DFF750091F04A8F0331F00B8F04AFF500DFF04A8F500ABF0414F0331F00DFF04A8F04A8F0091F3500DFF04A8F0331F00DAF04A8F04A8F0087F04A8F04A8F270904A8F40036F04AFF0204A8F0A0414F4204A8F04A8F930204A8F4104A8F04A8F604A8F04A8F04E3F704AFF0414F30416F0399F50),
  (7, 7, 0x7340301F180902, 106, 0x416F04C8F0257F0416F7C0416F04AFF023EF0416F03ABF01A5F0444F0416F0139F0416F0416F01A5F0416F0414F01A3F04C5F0416FE04ACF0412F01A1F0416F047AF020CF0416F3018AF0416F0378F0107F0416F3B0416F047AF0209F0416F0399F0128F0416F0416F0157F70399F013DF03ABF03AEF013DF04AFF0399F0157F0392F0399F0121F0414F03AEF013DF0379F0416F0108F30399F013DF0416F020416F0416F17080416F4D04AFF010416F0001DF0414F410416F0416F83010416F0416F604A8F704AFF0414F30399F0),
  (8, 8, 0x7340301F18090100, 140, 0x416F04C8F0257F0416F7C0416F04AFF023EF0416F03ABF01A5F0444F0416F0139F0416F0416F01A5F0416F0414F01A3F04C5F0416FE04ACF0412F01A1F0416F047AF020CF0416F3018AF0416F0378F0107F0416F3B0416F047AF0209F0416F0399F0128F0416F0416F0157F70399F013DF03ABF03AEF013DF04AFF0399F0157F0392F0399F0121F0414F03AEF013DF0379F0416F0108F30399F013DF0416F500DFF0416F0416F00DAF75008CF0416F0331F00C0F04AFF500DAF0416F5009FF0414F0331F00DAF0416F0416F008CF3500DAF0416F0416F0087F0416F020416F0416F17080416F4D04AFF010416F0001DF0414F410416F0416F83010416F0416F60416F0416F04E3F04A8F704AFF0414F30399F50),
  (6, 6, 0x7343301F180E, 84, 0x399F020399F090399F0399F023EF0399F0399F240399F0139F00399F60399F0399F0128F0399F0399F200399FE40399F60399F0399F01A1F0399F047AF020CF0399F320399F0399F6030107F0399F3B0399F047AF0209F0399F0399F01A5F40399F100399F80399F0399F013DF0399F0399F10399F0399F01A3F0399F0399F130399F018AF047AF0399F103AEF00399F0399F30399F),
  (7, 7, 0x7340301F180E02, 106, 0x399F04C8F0257F0399F70128F0399F0399F023EF0399F0399F0128F0444F0399F0139F0399F0399F0128F0399F0399F015CF04C5F0399FE0399F0399F01A1F0399F047AF020CF0399F30128F0399F0399F0107F0399F3B0399F047AF0209F0399F0399F01A5F70399FC04C8F0399F013DF0399F0399F013DF0399F0399F0157F0399F0399F01A3F0399F0399F013DF30399F018AF047AF0399F013DF0399F020399F0399F04E3F7060399F40036F0399F060399F0001DF0399F460399F0399F630018AF0399F4103AEF70399F0399F30399F0),
  (7, 7, 0x7341301F180E01, 115, 0x399F020399F090399F0399F023EF0399F0399F240399F0139F00399F60399F0399F0128F0399F0399F200399FE40399F60399F0399F01A1F0399F047AF020CF0399F320399F0399F6030107F0399F3B0399F047AF0209F0399F0399F01A5F40399F100399F80399F0399F013DF0399F0399F10399F0399F01A3F0399F0399F130399F018AF047AF0399F10399F500DFF0399F0399F04E4F0560399F0331F003AF0399F50087F0399F50021F0399F0331F0087F0399F0399F0087F35018AF0399F0331F00DAF03AEF00399F0399F30399F5),
  (7, 7, 0x7342301F180E00, 115, 0x399F500DFF0399F50091F0399F0399F023EF0399F0399F00DFF0331F0399F0139F50399F0087F0399F0399F0128F0399F0399F00DFF50399FE0331F0399F0087F0399F0399F01A1F0399F047AF020CF0399F300DFF0399F0399F0087F530107F0399F3B0399F047AF0209F0399F0399F01A5F0331F0399F00DAF50399F008CF0399F0399F013DF0399F0399F00DAF0399F0399F01A3F0399F0399F00DAF30399F018AF047AF0399F00DAF0399F020399F0399F04E5F5060399F40052F0399F060399F00051F0399F460399F0399F630018AF0399F4103AEF50399F0399F30399F0),
  (8, 8, 0x7340301F180E0100, 140, 0x399F04C8F0257F0399F70128F0399F0399F023EF0399F0399F0128F0444F0399F0139F0399F0399F0128F0399F0399F015CF04C5F0399FE0399F0399F01A1F0399F047AF020CF0399F30128F0399F0399F0107F0399F3B0399F047AF0209F0399F0399F01A5F70399FC04C8F0399F013DF0399F0399F013DF0399F0399F0157F0399F0399F01A3F0399F0399F013DF30399F018AF047AF0399F013DF0399F500DFF0399F0399F04E3F750087F0399F0331F00B8F0399F50087F0399F5009FF0399F0331F0087F0399F0399F0087F35018AF0399F0331F00DAF0399F020399F0399F04E4F7060399F40036F0399F060399F0001DF0399F460399F0399F630018AF0399F410399F0399F04E5F03AEF70399F0399F30399F50),
  (7, 7, 0x8B7340301F180E, 100, 0xC00600200900023EF00600023EF002000139F0001A3F00600A00200E0001A1F006000108F009002000107F00B000209F0001A5F00100800D0010001A3F0010080010400000),
  (6, 6, 0x7A7345301F18, 81, 0x100800200900D00100023EF002000139F00600E00100A00200E0060001A1F00800100900200600C00B000209F00440F0000),
  (7, 7, 0x7A7340301F1809, 100, 0x100800200900D00100023EF002000139F000121F00100A00200E0001A1F008001009002000107F00B000209F000128F0004E3F00600013AF006000121F00600600018AF00440F00000),
  (6, 6, 0x737145301F0E, 78, 0x2009002009000107F00600023EF002000139F00600A00200E0060001A1F0001A5F00100800100800D0010001A3F001400000),
  (7, 7, 0x737140301F0E09, 97, 0x200900200900023EF002000139F00A00200E0001A1F0001A5F00100800100800D0010001A3F001000128F000108F0060004E3F00600013AF006000121F00600013DF4000000),
  (6, 6, 0x73704530180E, 78, 0x200A0020090060001A3F00023EF002000139F00600900200600C00B0001A5F00100E00100800D001008001400000),
  (7, 7, 0x73704030180E09, 97, 0x200A00200900023EF002000139F009002000107F00B0001A5F001000121F00100800D001008001000128F0060001A3F0004E3F00600013AF00600600018AF00013DF4000000),
  (6, 6, 0x736A451F180E, 78, 0x2000139F00200900600023EF00A00200E00600900200600C000209F0001A5F00100D0010080001A3F001008001400000),
  (7, 7, 0x736A401F180E09, 97, 0x200013AF00200900A00200E009002000107F000209F0001A5F00100D0010080001A3F001008001000128F00600023EF0004E3F006000121F00600600018AF00013DF4000000),
  (7, 7, 0x7365301F180E09, 97, 0x900200023EF00200A0020001A1F00900200B000209F0001A5F00800100D0010001A3F001008001000128F00600C00013AF006000121F00600600018AF00013DF4000000),
  (6, 6, 0x45301F18150E, 81, 0x440139F44644E4464401A1F44644C44B440209F442409440139F40240A44244940244144844D4414401A3F441448441444400440F),
  (7, 7, 0x40301F18150E09, 100, 0x440139F44E4401A1F440107F44B440209F44240944013AF40240A44244940244144844D4414401A3F4414484414404E3F44644013AF446440121F44644644018AF44013DF444400440F4),
  (6, 6, 0x8A40301F1814, 78, 0x200900013DF002000139F00A00200E0001A1F009002000107F00B000209F000128F00200C0060001BFF0060001A3F00600600020CF04A8F00000),
  (7, 7, 0x7340301F18140E, 103, 0x200900023EF002000139F00A00200E0001A1F009002000107F00B000209F000128F00C00600013AF0060001A3F00600600020CF0004E3F00C00013DF00013DF000157F0001A3F00013DF00018AF00013DF4000000),
  (6, 6, 0x7940301F1814, 78, 0x200900013DF002000139F00A00200E0001A1F009002000107F00B000209F000128F00100100800D001000128F001008001400000),
  (7, 7, 0x7340301F181409, 103, 0x200900023EF002000139F00A00200E0001A1F009002000107F00B000209F0001A5F00100800D0010001A3F0010080010004E3F000157F00013DF00013DF000157F000121F00013DF000108F00013DF4000000),
  (5, 5, 0x7348301F0F, 53, 0x200A00023EF00200B00A002000209F0001A1F0001A5F00100D00D0010001A3F00140000),
  (6, 6, 0x7340301F180F, 75, 0x200900023EF002000139F00A00200E0001A1F0090020004E3F00B000209F0001A5F00100800D0010001A3F001008001400000),
  (5, 5, 0x734830230E, 56, 0x200A00023EF00200B00A002006000209F0001A1F0001A5F00100D00D0010001A3F00140000),
  (6, 6, 0x73403023180E, 78, 0x200900023EF002000139F00A00200E0001A1F0090020004E3F00B006000209F0001A5F00100800D0010001A3F001008001400000),
  (5, 5, 0x7348341F0E, 56, 0x200A00023EF00200600B00A002000209F0001A1F0001A5F00100D00D0010001A3F00140000),
  (6, 6, 0x7340341F180E, 78, 0x200900023EF002000139F00A00200E0001A1F0090020004E3F00600B000209F0001A5F00100800D0010001A3F001008001400000),
  (6, 6, 0x7344301F180E, 78, 0x200900023EF002000139F00A00200E0001A1F00900200600C00B000209F0001A5F00100800D0010001A3F001008001400000),
  (5, 5, 0x7448301F0E, 53, 0x200A00023EF00200B00A002000209F0001A1F0001A5F00100D00D0010001A3F00140000),
  (6, 6, 0x7440301F180E, 75, 0x200900023EF002000139F00A00200E0001A1F0090020004E3F00B000209F0001A5F00100800D0010001A3F001008001400000),
  (6, 6, 0x7348301F0E03, 66, 0x200A00023EF00200B00A002000209F0001A1F0001A5F00100D00D0010001A3F0010004E4F0004E7F0004E9F0004EBF400000),
  (7, 7, 0x7340301F180E03, 91, 0x200900023EF002000139F00A00200E0001A1F0090020004E3F00B000209F0001A5F00100800D0010001A3F0010080010004E4F0004E6F0004E7F0004E9F0004EBF4000000),
  (5, 5, 0x734A302918, 62, 0x200900023EF002000139F00600A00100100800D00100900200600C00B00800140000),
  (6, 6, 0x734030292718, 87, 0x200900023EF002000139F00A00100100800D00100A0020004E3F0060001A1F00600013DF001009002000107F00B00800100600018AF400000),
  (5, 5, 0x734A302D0E, 59, 0x200900023EF002000139F00600900200600C00B0001A5F00100800D00100800140000),
  (6, 6, 0x7340302D270E, 84, 0x200900023EF002000139F00900200E00B00A0020004E3F00600013AF00600600018AF0001A5F00100800D00100800100013DF001400000),
  (5, 5, 0x734A3D180E, 59, 0x200900A00200E00600900200600C00B0001A5F00100800D00100800140000),
  (6, 6, 0x73403D27180E, 84, 0x200900A00200E00A0020004E3F0060001A1F006009002000107F00B00600018AF0001A5F00100800D00100013DF001008001400000),
  (6, 6, 0x734A301F180E, 78, 0x200900023EF002000139F00600A0020004E4F00900200600C00B0004E6F0001A5F00100800D0010004E8F001008001400000),
  (7, 7, 0x734030271F180E, 106, 0x200900023EF002000139F00A0020004E3F00600013AF00600A00200E0004E4F009002000107F00B00600018AF0004E6F0001A5F00100800D00100013DF0010004E8F0010080014000000),
  (5, 5, 0x734D3B1F0E, 59, 0x200900900200600C00A00200E006000209F0001A5F0010080080010001A3F00140000),
  (6, 6, 0x73403B381F0E, 84, 0x2009009002000139F000128F0020004E3F00600600018AF00A00200E000209F000121F0060001A5F00100800800100D0010001A3F001400000),
  (5, 5, 0x734D3D180E, 59, 0x200900A00200E00600900200600C000209F0001A5F00100800D00100800140000),
  (6, 6, 0x73403D38180E, 84, 0x200900A00200E000128F0020004E3F0060001A1F006009002000107F000209F00600018AF0001A5F00100800D00100D001008001400000),
  (5, 5, 0x7E4D1F180E, 62, 0x200900A00200E00600900200600C000209F00D0010010080001A3F00100800140000),
  (6, 6, 0x7E40381F180E, 87, 0x2009000128F0020004E3F00600A00200E000223F006009002000107F00600018AF000209F00D00100100800D0010001A3F001008001400000),
  (6, 6, 0x734D301F180E, 78, 0x20090004E4F00200A00200E0060004E6F00900200600C0004E8F000209F0001A5F00100800D0010001A3F001008001400000),
  (7, 7, 0x734038301F180E, 106, 0x2009000128F0020004E3F0060004E4F002000139F00A00200E000121F0060004E6F009002000107F00600018AF0004E8F000209F0001A5F00100800D00100D0010001A3F0010080014000000),
  (6, 6, 0x7364301F180E, 84, 0x900200023EF00200023EF00600A0020001A3F0060001A1F009002006000107F00B000209F0001A5F00800100D0010001A3F001008001400000),
  (5, 5, 0x7345302D29, 62, 0x200900023EF002000139F00600900200600C00B00A00100100800D00100800140000),
  (6, 6, 0x734530291F18, 81, 0x200900023EF002000139F00600A00100100800D00100A0020004F4F0060001A1F00900200600C00B0080010004E3F400000),
  (6, 6, 0x7345391F180E, 84, 0x200900023EF002000139F00600A00200E0060001A1F00E00900200600B00B000002F000209F0001BFF0001BBF00D0001A1F00D00B00D400000),
  (6, 6, 0x8A7345301F18, 81, 0x1008000257F00600D00100023EF000139F000139F0060001A3F0010001A5F00E00E0060001A1F00800100020CF000107F00600C00B000209F0416F40000),
  (6, 6, 0x8A45301F180E, 81, 0x200900023EF002000139F00600A00200E0060001A1F00900200600C00B000209F00C0060001BFF000139F0001A3F00E00018AF000107F04A8F00000),
  (5, 5, 0x73453D2D0E, 62, 0x200900A002000139F00600900200600C00B00B0001A5F00100800D00100800140000),
  (6, 6, 0x7345302D1F0E, 81, 0x200900023EF002000139F00600900200600C00B00A0020004F7F0060004E3F0001A5F00100800D0010080010004E8F001400000),
  (5, 5, 0x73453B2D0E, 62, 0x2009009002006000209F00900200600B00B00E0001A5F00100800800100800140000),
  (6, 6, 0x7345302D180E, 81, 0x200900023EF002000139F006009002006000224F0001A1F009002006000209F0004E3F0001A5F00100800D001008001008001400000),
  (5, 5, 0x73453D3B0E, 62, 0x200900A00200E00600900200600C00B000209F0001A5F00100800D00100800140000),
  (5, 5, 0x7E453B1F0E, 62, 0x200900900200600C00A00200E006000209F00D0010010080080010001A3F00140000),
  (6, 6, 0x73453B301F0E, 81, 0x200900900200600C0004E3F0020004F6F00600A00200E006000209F0004E4F0001A5F00100800800100D0010001A3F001400000),
  (6, 6, 0x73453B1F180E, 81, 0x20090090020060001BBF00A00200E0060001A1F00900200600B0004E7F0001A5F0010080080010001A3F001008001400000),
  (6, 6, 0x73453D30180E, 81, 0x200900A00200E006000223F0020004F6F00600900200600C000209F0004E6F0001A5F00100800D00100D001008001400000),
  (6, 6, 0x73453D1F180E, 81, 0x200900A002000139F00600A0020004FDF00600900200600C00B0004EBF0001A5F00100800D0010001A1F001008001400000),
  (6, 6, 0x7D734530180E, 84, 0xE006000224F00A0001A1F00E000223F00A000139F006000209F000001F000209F00A006000209F00B0001A3F0010001A5F00100800D001008001040000),
  (6, 6, 0x7E45301F180E, 81, 0x20090004F7F00600A00200E006000223F00900200600C0004E8F000209F00D00100100800D0010001A3F001008001400000),
  (7, 6, 0x7345301F180E, 116, 0x20257F20969004E3F023EF023EF020139F2004F6F0139F0139F06023EF60A04E4FA02E2004FEFEE0601A3F6004E5F04E6F01A1F09020CF9020107F2060107F60C018AFC004E7F04E8FB004EBF04EDF0209F004EFF04F0F01A5F0C110688004F1FDD00139F11001A3F04F2F01A3F0E110018AF8800107F1140515F004F4F00518F0051AF0051CF0051EF),
  (7, 7, 0x734540301F180E, 106, 0x200900200900023EF00200013AF006000139F00A002000121F00600E0001A1F00900200600018AF000107F00B000209F0001A5F00100800100800D0010001A3F0010080014000000),
  (7, 7, 0x7345301F180E09, 109, 0x200900023EF002000139F0001BBF00A00200E000224F0001A1F009002000107F00C00B000209F0001A5F00100800D0010001A3F00100800100015CF000139F00023EF00E0001A3F000107F00018AF000157F4000000),
  (6, 6, 0x8A7940301F18, 78, 0x128F001001008000257F00600D00100023EF006000139F000128F0010001A5F00600E0001A1F00800100600018AF000107F00B000209F0416F40000),
  (7, 7, 0x797340301F180E, 103, 0x257F006000257F000128F00023EF00600023EF000128F000139F000121F006000128F00015CF00E0001A1F00600018AF00020CF000128F000107F00B000209F00013DF0004E3F00100800D0010001A3F0010080014400000),
  (7, 7, 0x7940301F180E09, 103, 0x200900023EF002000139F00A00200E0001A1F009002000107F00B000209F0001A5F00100800D0010001A3F00100800100015CF000128F00013AF000128F000128F00015CF000108F000128F000516F4000000),
  (6, 6, 0x7340302D2909, 84, 0x200900023EF002000139F009002000107F00B00A00100100800D001008001000128F0004F9F00600013AF00600600018AF00013DF001400000),
  (6, 6, 0x734930291809, 84, 0x200900023EF002000139F00A00100100800D001009002000107F00B008001000128F00050BF00600013AF00600E00100600018AF400000),
  (7, 7, 0x734030291F1809, 106, 0x200900023EF002000139F00A00100100800D00100A0020004E3F0001A1F009002000107F00B0080010004E4F000128F0004FAF00600013AF00600013DF00100050BF00600600018AF4000000),
  (7, 7, 0x7340391F180E09, 109, 0x200900023EF002000139F000139F00A00200E0001A1F000223F009002000107F00B000002F000209F0001BFF0001BBF00D0001A1F00D00B00D000128F0004FAF00600013AF006000121F00600600B00013DF4000000),
  (7, 7, 0x8A7340301F1809, 103, 0x1008000257F00C00D00100023EF0001A5F000139F0001A3F0010001A5F0001A3F00E0001A1F00800100020CF00018AF000107F00B000209F00013DF0004E9F0004FAF00600013AF006000121F00600600018AF0416F400000),
  (7, 7, 0x8A40301F180E09, 103, 0x200900023EF002000139F00A00200E0001A1F009002000107F00B000209F00C000257F0001BFF00023EF0001A3F0001BFF00018AF00020CF000128F0004FAF00600013AF006000121F00600600018AF00051EF04A8F000000),
  (6, 6, 0x73403D2D0E09, 81, 0x200900A002000139F009002000107F00B00B0001A5F00100800D001008001000128F0004FAF00600013AF00600600018AF00013DF400000),
  (6, 6, 0x7349302D0E09, 81, 0x200900023EF002000139F009002000209F000107F00B0001A5F00100800D001008001000128F00050FF00600013AF006006000224F00013DF400000),
  (7, 7, 0x7340302D1F0E09, 103, 0x200900023EF002000139F009002000107F00B00A0020004E3F0004E4F0001A5F00100800D0010080010004EAF001000128F0004FBF00600013AF00600600018AF00050FF00600013DF4000000),
  (6, 6, 0x73403B2D0E09, 81, 0x2009009002000139F00900200E00B0001A1F0001A5F001008008001008001000128F0004FBF006006000209F00600B00013DF400000),
  (6, 6, 0x7348302D0E09, 81, 0x200A00023EF002000139F009002000209F00E0001A1F0001A5F00100D00D001008001000128F006000209F00013AF0060060001A3F00013DF400000),
  (7, 7, 0x7340302D180E09, 103, 0x200900023EF002000139F00900200E0001A1F0090020004E3F0004E4F0001A5F00100800D001008001008001000128F0004FCF00600013AF0060060001A3F006000209F00013DF4000000),
  (6, 6, 0x73403D3B0E09, 81, 0x200900A00200E009002000107F00B000209F0001A5F00100800D001008001000128F0004FCF006000121F00600600018AF00013DF400000),
  (6, 6, 0x734C3B1F0E09, 81, 0x200900900200B000107F00A00200E000209F0001A5F0010080080010001A3F001000128F00050FF0060060001BBF000121F00600013DF400000),
  (6, 6, 0x7E403B1F0E09, 84, 0x2009009002000107F00A00200E000209F00D0010010080080010001A3F001000128F0020004FDF00600600018AF000121F00600013DF400000),
  (7, 7, 0x73403B301F0E09, 103, 0x2009009002000107F0004E3F0020004E4F00A00200E000209F0004E5F0001A5F00100800800100D0010001A3F001000128F0004FDF00600600018AF000510F006000121F00600013DF4000000),
  (6, 6, 0x73483B1F0E09, 81, 0x200A00900200B000139F00A00200E0001A1F0001A5F00100D0080010001A3F001000128F00600B00600023EF000121F00600013DF400000),
  (7, 7, 0x73403B1F180E09, 103, 0x2009009002000139F00A00200E0001A1F0090020004E3F0004EAF0001A5F0010080080010001A3F001008001000128F0004FEF00600600023EF000121F00600600B00013DF4000000),
  (6, 6, 0x734948300E09, 81, 0x200900200A000209F000209F00023EF0020001A1F00B0001A5F00100800100D00D001000128F000107F006006000224F00013AF00600013DF400000),
  (6, 6, 0x734C481F0E09, 81, 0x200900200A00B00B00A0020001A1F000209F0001A5F00100800100D0001A3F001000128F000107F0060060001BBF000121F00600013DF400000),
  (7, 7, 0x734840301F0E09, 103, 0x200A00200900023EF00200B0004E3F00A002000209F0004E4F0001A1F0001A5F00100D00100800D0010001A3F001000128F00600018AF000107F00600013AF006000121F00600013DF4000000),
  (7, 7, 0x7348301F180E09, 103, 0x200A00023EF002000139F00A00200E0001A1F0090020004E7F0004EDF0001A5F00100D00D0010001A3F001008001000128F00600C00013AF006000121F006006000521F00013DF4000000),
  (6, 6, 0x734C3D180E09, 81, 0x200900A00200E00E009002000107F000209F0001A5F00100800D001008001000128F000516F006000139F00600600018AF00013DF400000),
  (7, 7, 0x73403D30180E09, 103, 0x200900A00200E000223F0020004E3F009002000107F000209F0004EDF0001A5F00100800D00100D001008001000128F000503F006000121F006000516F00600600018AF00013DF4000000),
  (6, 6, 0x73493D180E09, 81, 0x200900A00200E000139F009002000107F00B0001A5F00100800D001008001000128F00051EF00600E00600600018AF00013DF400000),
  (7, 7, 0x73403D1F180E09, 103, 0x200900A002000139F00A0020004E3F009002000107F00B0004F5F0001A5F00100800D0010001A1F001008001000128F000504F00600013AF00600051EF00600600018AF00013DF4000000),
  (6, 6, 0x734C49180E09, 81, 0x200900200900E0001A1F00900200B000209F0001A5F001008001008008001000128F00E006000139F00600600018AF00013DF400000),
  (7, 7, 0x73494030180E09, 103, 0x200900200900023EF0020001A1F0004E3F009002000209F0004EBF00B0001A5F00100800100800D001008001000128F000121F00600E00600013AF00600600018AF00013DF4000000),
  (7, 7, 0x7349301F180E09, 103, 0x200900023EF002000139F00A0020004E6F009002000107F00B0004F7F0001A5F00100800D0010004FDF001008001000128F000520F00600013AF00600E00600600018AF00013DF4000000),
  (7, 7, 0x7D734030180E09, 109, 0xE00E000224F00A0001A1F0001A1F000223F00A000139F000209F000001F000209F00A000107F00B0001A3F0010001A5F00100800D001008001000121F006000128F000507F00600013AF006006000209F00013DF0400000),
  (7, 7, 0x734C401F180E09, 103, 0x200900200900A0020001A1F0004E6F00900200B0004EDF000209F0001A5F0010080010080001A3F001008001000128F00013AF006000139F006000121F00600600018AF00013DF4000000),
  (6, 6, 0x7E4C1F180E09, 84, 0x200900A00200E009002000107F000209F00D0010010080001A3F001008001000139F00200051DF006000121F00600600018AF00013DF400000),
  (7, 7, 0x734C301F180E09, 103, 0x20090004E3F00200A00200E0004ECF009002000107F0004F5F000209F0001A5F00100800D0010001A3F001008001000128F00051CF006000139F006000121F00600600018AF00013DF4000000),
  (7, 7, 0x7E40301F180E09, 106, 0x20090004E4F00A00200E000223F009002000107F0004F5F000209F00D00100100800D0010001A3F001008001000128F00200050AF00600051EF006000121F00600600018AF00013DF4000000),
  (8, 7, 0x7340301F180E09, 146, 0x20257F209C9004E3F023EF023EF02013AF2004E4F04E6F0139F0A04E7FA0201A3F2004E8F04E9FE004EBF04EDF01A1F09020CF902018AF2004EFF04F0F0107F004F3F04F5FB004F9F04FCF0209F004FFF0500F01A5F0C1100257F8800501FDD0023EF11001A3F0502F01A3F00121F110018AF880020CF1100505F0506F0128F00508F0509F050AF0C660013AF051DF013AF0023EF6600121F0525F0121F001A3F6600108F660018AF052DF018AF00538F053AF013DF4053CF0053EF0053FF00541F00543F00545F00547F),
  (7, 7, 0x7340301F190E09, 115, 0x5500DFF55955023EF5500DFF550139F5500ABF5500DFF55E5501A1F502502550107F500107F54B50B500209F540209F5501A5F5500DAF5585500C0F5500DAF5501A3F5500DAF451051550128F550055F55655013AF556550121F55655605018AF55013DF0331F555055),
  (7, 7, 0x7341301F180E09, 115, 0x50250955023EF552450139F050139F5500ABF55205E45E5501A1F550091F552550107F050107F55B550209F5501A5F4510585500C0F5515501A3F55155008CF551550128F55605655013AF550087F550121F550087F550087F55018AF55013DF0331F055555),
  (7, 7, 0x7345301F180E00, 115, 0x5500DFF550091F55023EF5500DFF550139F550087F5500ABF5500DFF55E550087F5501A1F550091F5500DFF550087F55C55B550209F5501A5F5500DAF55008CF5500C0F5500DAF5501A3F5500DAF55008CF5500DAF502556506540036F500139F50001DF54E550055F500107F5410331F555550),
  (8, 8, 0x7340301F180E0900, 140, 0x5500DFF550091F55023EF5500DFF550139F5500ABF5500DFF55E5501A1F550091F5500DFF550107F55B550209F5501A5F5500DAF55008CF5500C0F5500DAF5501A3F5500DAF55008CF5500DAF550128F5504E3F550087F55013AF550087F550121F550087F550087F55018AF55013DF5025504E4F50C540036F50023EF50001DF5401A3F5504E5F50018AF5415560331F5555550),
  (7, 7, 0x7340301F1A0E09, 115, 0x200900023EF002000139F00A00200E0001A1F0000DFF002000107F000107F00B00B000209F000209F0001A5F00100800D0010001A3F0010000DAF001000128F0000D2F00600013AF006000121F00600600018AF00013DF4000000),
  (7, 7, 0x7342301F180E09, 115, 0x200900023EF002000139F000139F00A00200E00E0001A1F009002000107F000107F00B000209F0001A5F00100800D0010001A3F001008001000128F000087F00600013AF006000121F00600600018AF00013DF4000000),
  (7, 7, 0x7345301F180E01, 115, 0x200900023EF002000139F00600A00200E0060001A1F00900200600C00B000209F0001A5F00100800D0010001A3F0010080010000DFF000087F0060000B8F000139F00009FF00E0000D2F000107F0000DAF4000000),
  (8, 8, 0x7340301F180E0901, 140, 0x200900023EF002000139F00A00200E0001A1F009002000107F00B000209F0001A5F00100800D0010001A3F001008001000128F0004E3F00600013AF006000121F00600600018AF00013DF0000DFF0004E4F00C0000B8F00023EF00009FF0001A3F0004E5F00018AF0000DAF000087F40000000),
  (4, 5, 0x7D40391B09, 20, 0x4C8F70414F0392F704C8F040378F0400399F03AEF036EF703AEF0399F0379F0),
  (5, 6, 0x7340391F1B09, 28, 0x4C8F704AFF03ABF704C8F04E3F0414F04C5F0414F04AFF000378F040040399F036EF703AEF0399F0399F03AEF0379F0),
  (5, 6, 0x7D40301B0E09, 28, 0x4C8F704AFF0414F0444F040378F0400414F0392F704C8F04E4F04AFF400399F03AEF036EF703AEF0399F0379F003AEF),
  (6, 7, 0x7340301F1B0E09, 36, 0x4C8F704AFF03ABF0444F04E3F0414F04C5F0412F000378F040040416F704C8F04E4F04AFF0414F0392F400399F036EF703AEF0399F0399F03AEF0379F003AEF),
  (4, 5, 0x7D43391809, 20, 0x40414F0392F40047AF30378F03047AF0399F03AEF036BF003AEF0399F0379F3),
  (5, 6, 0x7343391F1809, 28, 0x4AFF03ABF4004E3F0414F040414F04AFF047AF30378F03047AF047AF0399F036BF003AEF0399F0399F03AEF0379F3),
  (5, 6, 0x7D4330180E09, 28, 0x404AFF0414F40047AF30378F030414F0392F4004E4F04AFF3047AF0399F03AEF036BF003AEF0399F0379F303AEF),
  (6, 7, 0x7343301F180E09, 36, 0x4AFF03ABF4004E3F0414F040412F047AF30378F03047AF0416F4004E4F04AFF0414F0392F3047AF0399F036BF003AEF0399F0399F03AEF0379F303AEF),
  (4, 5, 0x7D45391802, 20, 0x4C8F70414F0392F704C8F047AF30379F33047AF04036BF040036EF0),
  (5, 6, 0x7345391F1802, 28, 0x4C8F704AFF03ABF704C8F04E3F0414F04C5F70414F04AFF047AF30379F33047AF047AF0036BF04004036EF0),
  (5, 6, 0x7D4530180E02, 28, 0x4C8F704AFF0414F0444F7047AF30379F330414F0392F704C8F04E4F04AFF3047AF04036BF040036EF04),
  (6, 7, 0x7345301F180E02, 36, 0x4C8F704AFF03ABF0444F704E3F0414F04C5F70412F047AF30379F33047AF0416F704C8F04E4F04AFF0414F0392F3047AF0036BF04004036EF04),
  (5, 6, 0x7D4039180902, 28, 0x4C8F70414F0392F704C8F047AF30378F3047AF0399F03AEF04E6F703AEF0399F0379F30404EAF04004EEF0036BF),
  (6, 7, 0x7340391F180902, 36, 0x4C8F704AFF03ABF704C8F04E3F0414F04C5F0414F04AFF047AF30378F3047AF047AF0399F04E6F703AEF0399F0399F03AEF0379F3004EAF0400404EEF0036BF),
  (6, 7, 0x7D4030180E0902, 36, 0x4C8F704AFF0414F0444F047AF30378F30414F0392F704C8F04E4F04AFF3047AF0399F03AEF04E6F703AEF0399F0379F303AEF0404EAF04004EEF04036BF),
  (7, 8, 0x7340301F180E0902, 44, 0x4C8F704AFF03ABF0444F04E3F0414F04C5F0412F047AF30378F3047AF0416F704C8F04E4F04AFF0414F0392F3047AF0399F04E6F703AEF0399F0399F03AEF0379F303AEF004EAF0400404EEF04036BF),
  (4, 5, 0x7D42391909, 20, 0x50331F0414F0392F0331F5040378F0400399F03AEF0370F503AEF0399F0379F0),
  (5, 6, 0x7342391F1909, 29, 0x5504AFF03ABF0331F504E3F0414F50331F0414F04AFF000378F040040399F0370F503AEF0399F0399F03AEF0379F0),
  (5, 6, 0x7D4230190E09, 29, 0x50331F04AFF0414F0331F5040378F0400414F0392F0331F504E4F04AFF400399F03AEF0370F503AEF0399F0379F003AEF),
  (6, 7, 0x7342301F190E09, 38, 0x5504AFF03ABF0331F504E3F0414F50331F0412F000378F040040416F0331F504E4F04AFF0414F0392F400399F0370F503AEF0399F0399F03AEF0379F003AEF),
  (5, 6, 0x7D4039190901, 29, 0x4C8F70414F0392F704C8F040378F0400399F03AEF036EF703AEF0399F0379F050331F04E6F50331F504F6F00370F),
  (6, 7, 0x7340391F190901, 38, 0x4C8F704AFF03ABF704C8F04E3F0414F04C5F0414F04AFF000378F040040399F036EF703AEF0399F0399F03AEF0379F0504E6F50331F550331F04F6F00370F),
  (6, 7, 0x7D4030190E0901, 38, 0x4C8F704AFF0414F0444F040378F0400414F0392F704C8F04E4F04AFF400399F03AEF036EF703AEF0399F0379F003AEF50331F04E6F50331F504F6F00331F0370F),
  (7, 8, 0x7340301F190E0901, 47, 0x4C8F704AFF03ABF0444F04E3F0414F04C5F0412F000378F040040416F704C8F04E4F04AFF0414F0392F400399F036EF703AEF0399F0399F03AEF0379F003AEF504E6F50331F550331F04F6F00331F0370F),
  (4, 5, 0x7D41391A09, 20, 0x40414F0392F4050331F0378F00331F50399F03AEF036BF003AEF0399F0379F5),
  (5, 6, 0x7341391F1A09, 29, 0x4AFF03ABF4004E3F0414F040414F04AFF550378F00331F550331F0399F036BF003AEF0399F0399F03AEF0379F5),
  (5, 6, 0x7D41301A0E09, 29, 0x404AFF0414F4050331F0378F00331F50414F0392F4004E4F04AFF0331F50399F03AEF036BF003AEF0399F0379F503AEF),
  (6, 7, 0x7341301F1A0E09, 38, 0x4AFF03ABF4004E3F0414F040412F550378F00331F550331F0416F4004E4F04AFF0414F0392F0331F50399F036BF003AEF0399F0399F03AEF0379F503AEF),
  (5, 6, 0x7D4139180901, 29, 0x40414F0392F40047AF30378F03047AF0399F03AEF036BF003AEF0399F0379F350331F04FAF00331F504E6F50370F),
  (6, 7, 0x7341391F180901, 38, 0x4AFF03ABF4004E3F0414F040414F04AFF047AF30378F03047AF047AF0399F036BF003AEF0399F0399F03AEF0379F3504FAF00331F550331F04E6F50370F),
  (6, 7, 0x7D4130180E0901, 38, 0x404AFF0414F40047AF30378F030414F0392F4004E4F04AFF3047AF0399F03AEF036BF003AEF0399F0379F303AEF50331F04FAF00331F504E6F50331F0370F),
  (7, 8, 0x7341301F180E0901, 47, 0x4AFF03ABF4004E3F0414F040412F047AF30378F03047AF0416F4004E4F04AFF0414F0392F3047AF0399F036BF003AEF0399F0399F03AEF0379F303AEF504FAF00331F550331F04E6F50331F0370F),
  (5, 6, 0x7D40391A0900, 29, 0x4C8F70414F0392F704C8F50331F0378F50331F50399F03AEF0373F703AEF0399F0379F50404EAF0400502F0036BF),
  (6, 7, 0x7340391F1A0900, 38, 0x4C8F704AFF03ABF704C8F04E3F0414F04C5F0414F04AFF550378F50331F550331F0399F0373F703AEF0399F0399F03AEF0379F5004EAF040040502F0036BF),
  (6, 7, 0x7D40301A0E0900, 38, 0x4C8F704AFF0414F0444F50331F0378F50331F50414F0392F704C8F04E4F04AFF0331F50399F03AEF0373F703AEF0399F0379F503AEF0404EAF0400502F04036BF),
  (7, 8, 0x7340301F1A0E0900, 47, 0x4C8F704AFF03ABF0444F04E3F0414F04C5F0412F550378F50331F550331F0416F704C8F04E4F04AFF0414F0392F0331F50399F0373F703AEF0399F0399F03AEF0379F503AEF004EAF040040502F04036BF),
  (5, 6, 0x7D4239180900, 29, 0x50331F0414F0392F0331F5047AF30378F53047AF0399F03AEF0370F503AEF0399F0379F3040502F04004F6F0036BF),
  (6, 7, 0x7342391F180900, 38, 0x5504AFF03ABF0331F504E3F0414F50331F0414F04AFF047AF30378F53047AF047AF0399F0370F503AEF0399F0399F03AEF0379F300502F0400404F6F0036BF),
  (6, 7, 0x7D4230180E0900, 38, 0x50331F04AFF0414F0331F5047AF30378F530414F0392F0331F504E4F04AFF3047AF0399F03AEF0370F503AEF0399F0379F303AEF040502F04004F6F04036BF),
  (7, 8, 0x7342301F180E0900, 47, 0x5504AFF03ABF0331F504E3F0414F50331F0412F047AF30378F53047AF0416F0331F504E4F04AFF0414F0392F3047AF0399F0370F503AEF0399F0399F03AEF0379F303AEF00502F0400404F6F04036BF),
  (5, 6, 0x7D4539180100, 29, 0x4C8F70414F0392F704C8F047AF30379F33047AF50331F0370F50331F50373F504036BF040036EF00502F),
  (6, 7, 0x7345391F180100, 38, 0x4C8F704AFF03ABF704C8F04E3F0414F04C5F70414F04AFF047AF30379F33047AF047AF50370F50331F550331F0373F50036BF04004036EF00502F),
  (6, 7, 0x7D4530180E0100, 38, 0x4C8F704AFF0414F0444F7047AF30379F330414F0392F704C8F04E4F04AFF3047AF50331F0370F50331F50373F50331F04036BF040036EF040502F),
  (7, 8, 0x7345301F180E0100, 47, 0x4C8F704AFF03ABF0444F704E3F0414F04C5F70412F047AF30379F33047AF0416F704C8F04E4F04AFF0414F0392F3047AF50370F50331F550331F0373F50331F0036BF04004036EF040502F),
  (6, 7, 0x7D403918090100, 38, 0x4C8F70414F0392F704C8F047AF30378F3047AF0399F03AEF04E6F703AEF0399F0379F350331F04EAF50331F504EEF50370F0404F2F04004FAF0036BF0502F),
  (7, 8, 0x7340391F18090100, 47, 0x4C8F704AFF03ABF704C8F04E3F0414F04C5F0414F04AFF047AF30378F3047AF047AF0399F04E6F703AEF0399F0399F03AEF0379F3504EAF50331F550331F04EEF50370F004F2F0400404FAF0036BF0502F),
  (7, 8, 0x7D4030180E090100, 47, 0x4C8F704AFF0414F0444F047AF30378F30414F0392F704C8F04E4F04AFF3047AF0399F03AEF04E6F703AEF0399F0379F303AEF50331F04EAF50331F504EEF50331F0370F0404F2F04004FAF04036BF0502F),
  (8, 9, 0x7340301F180E090100, 56, 0x4C8F704AFF03ABF0444F04E3F0414F04C5F0412F047AF30378F3047AF0416F704C8F04E4F04AFF0414F0392F3047AF0399F04E6F703AEF0399F0399F03AEF0379F303AEF504EAF50331F550331F04EEF50331F0370F004F2F0400404FAF04036BF0502F),
  (5, 5, 0x54301F1E09, 62, 0x430035F03203A4323301A1F43103133B330002F330209F330209F336032330139F33B33E330224F330107F330128F003FBF333),
  (6, 6, 0x54301F180E09, 84, 0x470035F07207A4727701A1F703FBF903273B7047AF0209F4710717701BBF770139F7701A5F77E3704E3F047AF70107F776072770139F7701BBF77E770224F770107F370128F77013DF077377),
  (6, 6, 0x57301F180E02, 84, 0x770139F7701BBF77E770224F7701A1F703FBF0107F730128F73B7047AF0209F77013DF770128F7701BBF770139F7701A5F77E37010DF047AF70107F776702740035F70270A7427793027410444F77370),
  (6, 6, 0x51301F1E0902, 84, 0x33023EF3301A3F3301A1F33C330107F33B330002F330209F330209F33010DF330128F330139F33B33E330224F330107F330128F3304E5F302340035F30230A342341301336303FBF3330),
  (7, 7, 0x51301F180E0902, 106, 0x77023EF7701A3F7701A1F703FBF018AF73B7047AF0209F77C770257F7701BBF770139F7701A5F77E3704E3F047AF70107F7704E4F770128F770139F7701BBF77E770224F770107F370128F77013DF7704E5F702740035F70270A7427793027417760444F773770),
  (6, 6, 0x52301F1E0901, 90, 0x430035F03203A4323301A1F43103133B330002F330209F330209F336032330139F33B33E330224F330107F330128F3304E7F05230331F00B7F3500DFF3500ABF30331F00DFF30331F00DAF3500DAF330087F003FBF3335),
  (7, 7, 0x52301F180E0901, 115, 0x470035F07207A4727701A1F703FBF903273B7047AF0209F4710717701BBF770139F7701A5F77E3704E3F047AF70107F776072770139F7701BBF77E770224F770107F370128F77013DF7704E7F05270331F00B7F7500DFF7500ABF70331F00DFF770091F3500DFF70331F00DAF770087F0773775),
  (6, 6, 0x53301F1E0900, 90, 0x331F300B7F5300DFF5300ABF0331F300DFF3301A1F0331F300DAF5300DAF33B330002F330209F330209F330087F5300DFF330139F33B33E330224F330107F330128F3304E9F502340035F30230A342341301336503FBF3330),
  (7, 7, 0x53301F180E0900, 115, 0x331F700B7F5700DFF5700ABF0331F700DFF7701A1F703FBF0091F5300DFF73B7047AF0209F0331F700DAF5700DAF7701BBF770139F7701A5F77E3704E3F047AF70107F770087F5700DFF770139F7701BBF77E770224F770107F370128F77013DF7704E9F502740035F70270A7427793027417765773770),
  (7, 7, 0x57301F180E0100, 115, 0x770139F7701BBF77E770224F7701A1F703FBF0107F730128F73B7047AF0209F77013DF770128F7701BBF770139F7701A5F77E37010DF047AF70107F770087F7500DFF70331F00B7F7500DFF7500ABF70331F00DFF770091F3500DFF70331F00DAF776702740035F70270A7427793027417704E9F0444F773750),
  (7, 7, 0x51301F1E090100, 115, 0x33023EF3301A3F3301A1F33C330107F33B330002F330209F330209F33010DF330128F330139F33B33E330224F330107F330128F3304E5F3500DFF30331F00B7F3500DFF3500ABF30331F00DFF30331F00DAF3500DAF330087F3304E7F302340035F30230A3423413013363304E9F303FBF33350),
  (8, 8, 0x51301F180E090100, 140, 0x77023EF7701A3F7701A1F703FBF018AF73B7047AF0209F77C770257F7701BBF770139F7701A5F77E3704E3F047AF70107F7704E4F770128F770139F7701BBF77E770224F770107F370128F77013DF7704E5F7500DFF70331F00B7F7500DFF7500ABF70331F00DFF770091F3500DFF70331F00DAF770087F7704E7F702740035F70270A7427793027417767704E9F0444F7737750),
  (5, 5, 0x7C54301F09, 62, 0x47AF023013047AFB3047AFB4047AFD0047AF1047AF047AF0209F3047AF0001F0047AF001CF4047AF1047AF047AF01A1F047AF047AF0107F3047AF0128F047AF047AF60047AF1047AF047AF0139F047AF047AF01BBF047AF047AFE047AF047AF0209F30047AF047DF047AF),
  (6, 6, 0x7354301F1809, 84, 0x7027017701BFF770139F47D071770224F77E07001CF4717701A1F7047AF04E3F730107F703FBF803173B7047AF0209F770128F776071770139F7701BBF77E770224F770107F37013DF707737),
  (6, 6, 0x7357301F1802, 84, 0x770128F770128F7701BFF770139F770139F7701BBF770224F77E77E770224F7701A1F7047AF0112F730107F703FBF0107F73013DF73B7047AF0209F70277670174D70170001CF74177830170444F7730),
  (6, 6, 0x7C51301F0902, 84, 0x47AF047AF0257F3047AF0107F3047AFB3047AFB047AF047AF023EF047AF047AF0209F3047AF0001F047AF047AF01A3F047AF047AF01A1F047AF047AF0107F3047AF0128F047AF047AF0112F047AF047AF013DF047AF047AF0139F047AF047AF01BBF047AF047AFE047AF047AF0209F047AF02301047AF047AF04E5F047AF01047AF4D047AF01047AF0001CF047AF41047AF047AF63047AF047AF047DF047AF0),
  (7, 7, 0x7351301F180902, 106, 0x770257F77C7701BFF770139F77023EF770224F77E7701A3F7701A1F7047AF04E3F730107F703FBF018AF73B7047AF0209F770128F7704E4F77013DF770139F7701BBF77E770224F770107F37013DF7027704E5F70174D70170001CF74177830177670444F77370),
  (6, 6, 0x7C52301F0901, 90, 0x47AF023013047AFB3047AFB4047AFD0047AF1047AF047AF0209F3047AF0001F0047AF001CF4047AF1047AF047AF01A1F047AF047AF0107F3047AF0128F047AF047AF60047AF1047AF047AF0139F047AF047AF01BBF047AF047AFE047AF047AF0209F047AF500DFF3500DAF047AF047AF04E7F051047AF0331F00C0F047AF500DAF047AF5009EF047AF0331F00DAF047AF047AF0087F30047AF047DF047AF5),
  (7, 7, 0x7352301F180901, 115, 0x7027017701BFF770139F47D071770224F77E07001CF4717701A1F7047AF04E3F730107F703FBF803173B7047AF0209F770128F776071770139F7701BBF77E770224F770107F37013DF7500DFF7704E7F05170331F00C0F7500DAF75009EF70331F00DAF77008CF3500DAF770087F7077375),
  (6, 6, 0x7C53301F0900, 90, 0x47AF500DFF3500DAF3047AFB3047AFB0331F047AF00C0F5047AF00DAF047AF047AF0209F3047AF0001F5047AF009EF0331F047AF00DAF047AF047AF01A1F047AF047AF0107F3047AF0128F047AF047AF0087F5047AF00DAF047AF047AF0139F047AF047AF01BBF047AF047AFE047AF047AF0209F047AF02301047AF047AF04E9F501047AF4D047AF01047AF0001CF047AF41047AF047AF635047AF047DF047AF0),
  (7, 7, 0x7353301F180900, 115, 0x7500DFF7500DAF7701BFF770139F0331F700C0F5700DAF770224F77E57009EF0331F700DAF7701A1F7047AF04E3F730107F703FBF008CF5300DAF73B7047AF0209F770128F770087F5700DAF770139F7701BBF77E770224F770107F37013DF7027704E9F50174D70170001CF7417783017767577370),
  (7, 7, 0x7357301F180100, 115, 0x770128F770128F7701BFF770139F770139F7701BBF770224F77E77E770224F7701A1F7047AF0112F730107F703FBF0107F73013DF73B7047AF0209F7500DFF770087F7500DAF70331F00C0F7500DAF75009EF70331F00DAF77008CF3500DAF70277670174D70170001CF7417783017704E9F70444F77350),
  (7, 7, 0x7C51301F090100, 115, 0x47AF047AF0257F3047AF0107F3047AFB3047AFB047AF047AF023EF047AF047AF0209F3047AF0001F047AF047AF01A3F047AF047AF01A1F047AF047AF0107F3047AF0128F047AF047AF0112F047AF047AF013DF047AF047AF0139F047AF047AF01BBF047AF047AFE047AF047AF0209F047AF500DFF3500DAF047AF047AF04E5F047AF500DAF047AF0331F00C0F047AF500DAF047AF5009EF047AF0331F00DAF047AF047AF0087F047AF02301047AF047AF04E7F047AF01047AF4D047AF01047AF0001CF047AF41047AF047AF6047AF047AF04E9F3047AF047AF047DF047AF50),
  (8, 8, 0x7351301F18090100, 140, 0x770257F77C7701BFF770139F77023EF770224F77E7701A3F7701A1F7047AF04E3F730107F703FBF018AF73B7047AF0209F770128F7704E4F77013DF770139F7701BBF77E770224F770107F37013DF7500DFF7704E5F7500DAF70331F00C0F7500DAF75009EF70331F00DAF77008CF3500DAF770087F7027704E7F70174D70170001CF7417783017767704E9F70444F773750),
  (5, 5, 0x7354301F1E, 62, 0x3023023301BDF33B430035F038330224F33E03001CF4383301A1F3301A5F330107F43103133B330002F330209F330209F3003FBF33),
  (5, 5, 0x7C54301F0E, 62, 0x47AF023023047AFB3047AFB4047AF0035F0047AF9047AF047AF0209F3047AF0001F0047AF001CF4047AF9047AF047AF01A1F3047AF01A5F047AF047AF0107F4047AF10047AF1047AF047AF01BBF047AF047AF0139F047AF047AF018CF047AF047AF0209F30047AF047DF047AF),
  (6, 6, 0x7354301F180E, 84, 0x70270277004AF770139F470035F076770224F77E07001CF4767701A1F7047AF04E3F730107F703FBF6030107F73B7047AF0209F7701A5F4710717701BBF770139F77002CF77E3704E4F047AF70107F707737),
  (6, 6, 0x7351301F1E02, 84, 0x330257F330128F3301BDF33B33023EF330224F33E3301A3F3301A1F3301A5F330107F33C330107F33B330002F330209F330209F3023304E5F308340035F30830001CF3483413013303FBF330),
  (5, 5, 0x7E51291802, 62, 0x770257F770139F7701BBF77E77C77E73B73B703FBF018AF730209F7047AF0209F70270277002CF706701741776300107F70444F730),
  (6, 6, 0x735130291802, 84, 0x770257F770128F7704E3F770139F77023EF770224F77E77C77E7701BBF77E7047AF018CF730107F703FBF018AF73B730209F7047AF0209F70277002CF706740035F706701741776300107F70444F7730),
  (6, 6, 0x7C51301F0E02, 84, 0x47AF047AF0257F3047AF0107F3047AFB3047AFB047AF047AF023EF047AF047AF0209F3047AF0001F047AF047AF01A3F047AF047AF01A1F3047AF01A5F047AF047AF0107F047AF047AFC047AF047AF013DF047AF047AF01BBF047AF047AF0139F047AF047AF018CF047AF047AF0209F047AF02302047AF047AF04E7F047AF09047AF40035F047AF09047AF0001CF047AF49047AF413047AF047AF047DF047AF0),
  (6, 6, 0x7E511F180E02, 84, 0x770257F770139F770224F77E7701A3F73B73B703FBF018AF7047AF0209F7701BBF770139F77C77013DF7704E5F77E3701BDF047AF70107F70270277004AF70670001CF746776300107F74170444F7370),
  (7, 7, 0x7351301F180E02, 106, 0x770257F770128F7704E3F770139F77023EF770224F77E7701A3F7701A1F7047AF04E4F730107F703FBF018AF73B7047AF0209F7701A5F77C77013DF7701BBF770139F7704E5F77E3704E7F047AF70107F7027704E8F706740035F70670001CF746776300107F74170444F77370),
  (6, 6, 0x7352301F1E01, 90, 0x3023023301BDF33B430035F038330224F33E03001CF4383301A1F3301A5F330107F43103133B330002F330209F330209F3500DFF3304EBF05830331F00B7F35008CF35009EF30331F008CF30331F00DAF3500DAF3003FBF335),
  (6, 6, 0x7C52301F0E01, 90, 0x47AF023023047AFB3047AFB4047AF0035F0047AF9047AF047AF0209F3047AF0001F0047AF001CF4047AF9047AF047AF01A1F3047AF01A5F047AF047AF0107F4047AF10047AF1047AF047AF01BBF047AF047AF0139F047AF047AF018CF047AF047AF0209F047AF500DFF3500DFF047AF047AF04EBF059047AF0331F00B7F047AF50091F047AF5009EF047AF0331F0091F047AF0331F00DAF30047AF047DF047AF5),
  (7, 7, 0x7352301F180E01, 115, 0x70270277004AF770139F470035F076770224F77E07001CF4767701A1F7047AF04E3F730107F703FBF6030107F73B7047AF0209F7701A5F4710717701BBF770139F77002CF77E3704E4F047AF70107F7500DFF7704EBF05670331F00B7F750087F75009EF70331F0087F770087F350107F70331F00DAF7077375),
  (6, 6, 0x7353301F1E00, 90, 0x3500DFF3500DFF3301BDF33B0331F300B7F53008CF330224F33E53009EF0331F3008CF3301A1F3301A5F330107F0331F300DAF5300DAF33B330002F330209F330209F3023304EEF508340035F30830001CF3483413013503FBF330),
  (6, 6, 0x7C53301F0E00, 90, 0x47AF500DFF3500DFF3047AFB3047AFB0331F047AF00B7F5047AF0091F047AF047AF0209F3047AF0001F5047AF009EF0331F047AF0091F047AF047AF01A1F3047AF01A5F047AF047AF0107F0331F047AF00DAF5047AF00DAF047AF047AF01BBF047AF047AF0139F047AF047AF018CF047AF047AF0209F047AF02302047AF047AF04EEF509047AF40035F047AF09047AF0001CF047AF49047AF4135047AF047DF047AF0),
  (7, 7, 0x7353301F180E00, 115, 0x7500DFF7500DFF7700C7F770139F0331F700B7F570087F770224F77E57009EF0331F70087F7701A1F7047AF04E3F730107F703FBF0087F530107F73B7047AF0209F7701A5F0331F700DAF5700DAF7701BBF770139F7700A9F77E3704E4F047AF70107F7027704EEF506740035F70670001CF746776300107F7417577370),
  (7, 7, 0x7351301F1E0100, 115, 0x330257F330128F3301BDF33B33023EF330224F33E3301A3F3301A1F3301A5F330107F33C330107F33B330002F330209F330209F3500DFF3304E5F35008CF30331F00B7F35008CF35009EF30331F008CF30331F00DAF3500DAF3023304E8F308340035F30830001CF3483413013304EEF3303FBF3350),
  (6, 6, 0x7E5129180100, 90, 0x770257F770139F7701BBF77E77C77E73B73B703FBF018AF730209F7047AF0209F7500DFF7500DFF7700A9F750087F7500DAF70331F00DAF770087F350107F70270277002CF706701741776300107F7704EEF70444F7350),
  (7, 7, 0x73513029180100, 115, 0x770257F770128F7704E3F770139F77023EF770224F77E77C77E7701BBF77E7047AF018CF730107F703FBF018AF73B730209F7047AF0209F7500DFF7700A9F750087F70331F00B7F750087F7500DAF70331F00DAF770087F350107F70277002CF706740035F706701741776300107F7704EEF70444F77350),
  (7, 7, 0x7C51301F0E0100, 115, 0x47AF047AF0257F3047AF0107F3047AFB3047AFB047AF047AF023EF047AF047AF0209F3047AF0001F047AF047AF01A3F047AF047AF01A1F3047AF01A5F047AF047AF0107F047AF047AFC047AF047AF013DF047AF047AF01BBF047AF047AF0139F047AF047AF018CF047AF047AF0209F047AF500DFF3500DFF047AF047AF04E7F047AF50091F047AF0331F00B7F047AF50091F047AF5009EF047AF0331F0091F047AF0331F00DAF047AF02302047AF047AF04EAF047AF09047AF40035F047AF09047AF0001CF047AF49047AF41047AF047AF04EEF3047AF047AF047DF047AF50),
  (7, 7, 0x7E511F180E0100, 115, 0x770257F770139F770224F77E7701A3F73B73B703FBF018AF7047AF0209F7701BBF770139F77C77013DF7704E5F77E3701BDF047AF70107F7500DFF7500DFF7700C7F750087F75009EF70331F0087F770087F350107F70331F00DAF70270277004AF70670001CF746776300107F7417704EEF70444F73750),
  (8, 8, 0x7351301F180E0100, 140, 0x770257F770128F7704E3F770139F77023EF770224F77E7701A3F7701A1F7047AF04E4F730107F703FBF018AF73B7047AF0209F7701A5F77C77013DF7701BBF770139F7704E5F77E3704E7F047AF70107F7500DFF7704E8F750087F70331F00B7F750087F75009EF70331F0087F770087F350107F70331F00DAF7027704EBF706740035F70670001CF746776300107F7417704EEF70444F773750),
  (5, 5, 0x8B7E512918, 62, 0x200600C006000257F00200100600A00100C001006000107F00900200018AF00800104000),
  (6, 6, 0x8B7351302918, 81, 0xC006000257F0020001BBF0060004E3F00200023EF00100600A00100C00100D001006000107F00900200018AF00B008001040000),
  (6, 6, 0x8B7E511F180E, 81, 0x200600C006000257F002000224F00600A0020001A3F006000107F00900200018AF000209F00D00100C0010004E4F001008001040000),
  (7, 7, 0x8B7351301F180E, 100, 0xC006000257F0020001BBF0060004E3F00200023EF000224F00600A0020001A3F0001A1F006000107F00900200018AF00B000209F0001A5F00C00100D0010004E4F0010080010400000),
  (4, 4, 0x7E7A5123, 37, 0x2001000257F002000257F00100A0020060010001A3F047AF000),
  (5, 5, 0x7A73513023, 50, 0x257F001000257F00200D0010004E3F00200023EF00600100A0020001A3F0001A1F03000),
  (4, 4, 0x7F7A511F, 37, 0x2001000257F002000257F00100A002000209F0010001A3F047AF000),
  (5, 5, 0x7A7351341F, 50, 0x257F001000257F00200D0010004E3F00200023EF000209F00100A0020001A3F0001A1F03000),
  (5, 5, 0x7A7451301F, 50, 0x257F001000257F00200D0010004E4F00200023EF000209F00100A0020001A3F0001A1F03000),
  (5, 5, 0x7E7A511F03, 47, 0x2001000257F002000257F00100A002000209F0010001A3F0004E5F000108F0004E7F047AF0000),
  (6, 6, 0x7A7351301F03, 63, 0x257F001000257F00200D0010004E3F00200023EF000209F00100A0020001A3F0001A1F0004E4F000108F0004E5F0004E7F030000),
  (6, 6, 0x7A7357301F18, 81, 0x6001000128F00200D001000144F002000139F00600E00100A00200E0060001A1F00800100900200600C00B000209F070000),
  (6, 6, 0x7E7A511F1809, 81, 0x2001000257F002000257F00100A00200E0010001A3F00900200800100018AF000209F000139F002000144F00600E0060060004E5F700000),
  (7, 7, 0x7A7351301F1809, 100, 0x257F001000257F00200D0010004E3F00200023EF00E00100A0020001A3F0001A1F00800100900200018AF00B000209F000128F0004E4F006000139F00600E0060060004E5F0700000),
  (6, 6, 0x737157301F0E, 78, 0x2009000128F002000107F006000144F002000139F00600A00200E0060001A1F0001A5F00100800013DF00100D001000126F001400000),
  (5, 5, 0x7E71512909, 59, 0x2009000257F00200A00100100800C001000139F002000107F006000126F00600E00140000),
  (6, 6, 0x737151302909, 78, 0x2009000257F0020004E3F00200023EF00A00100100800C00100D001000128F000107F006000126F006000139F00600E001400000),
  (6, 6, 0x7E71511F0E09, 78, 0x2009000257F00200A0020001A3F00D00100100800C0010004E4F001000139F002000107F006000144F00600E00600013DF400000),
  (7, 7, 0x737151301F0E09, 97, 0x2009000257F0020004E3F00200023EF00A0020001A3F0001A1F0001A5F00100800C00100D0010004E4F001000128F000107F0060004E6F006000139F00600E00600013DF4000000),
  (4, 4, 0x7E70510F, 34, 0x200A000257F00200D001001000209F00C0014000),
  (5, 5, 0x737051300F, 47, 0x200A000257F0020004E3F00200023EF0001A5F001000209F00C00100D00140000),
  (4, 4, 0x7F70510E, 34, 0x200A000257F00200D001001000209F00C0014000),
  (5, 5, 0x737051340E, 47, 0x200A000257F0020004E3F00200023EF0001A5F001000209F00C00100D00140000),
  (5, 5, 0x747051300E, 47, 0x200A000257F0020004E4F00200023EF0001A5F001000209F00C00100D00140000),
  (5, 5, 0x7E70510E03, 44, 0x200A000257F00200D001001000209F00C0010004E5F000108F0004E7F40000),
  (6, 6, 0x737051300E03, 60, 0x200A000257F0020004E3F00200023EF0001A5F001000209F00C00100D0010004E4F000108F0004E5F0004E7F400000),
  (6, 6, 0x73705730180E, 78, 0x200A000128F002006000224F000144F002000139F00600900200600C00B0001A5F00100E00013DF00100D001008001400000),
  (6, 6, 0x7E7051180E09, 78, 0x200A000257F00200900200018AF00D00100100E00C001008001000139F002006000224F000144F0060060004E5F00013DF400000),
  (7, 7, 0x73705130180E09, 97, 0x200A000257F0020004E3F00200023EF00900200018AF00B0001A5F00100E00C00100D001008001000128F006000224F0004E4F006000139F0060060004E5F00013DF4000000),
  (4, 4, 0x736A512A, 34, 0x200B000257F00200A00100100D00C0014000),
  (5, 5, 0x736A511F0F, 47, 0x200B000257F00200A0020001A3F0001A5F00100D00C0010004E3F00140000),
  (5, 5, 0x736A51230E, 47, 0x200B000257F00200A0020001A3F0001A5F00100D00C0010004E4F00140000),
  (4, 4, 0x746A5129, 34, 0x200B000257F00200A00100100D00C0014000),
  (5, 5, 0x746A511F0E, 47, 0x200B000257F00200A0020001A3F0001A5F00100D00C0010004E3F00140000),
  (5, 5, 0x736A512903, 44, 0x200B000257F00200A00100100D00C0010004E4F000108F0004E7F40000),
  (6, 6, 0x736A511F0E03, 60, 0x200B000257F00200A0020001A3F0001A5F00100D00C0010004E3F0010004E4F000108F0004E6F0004E7F400000),
  (6, 6, 0x736A571F180E, 78, 0x2000139F000128F0020060001BBF00A00200E00600900200600C000209F0001A5F00100D00013DF001000126F001008001400000),
  (6, 6, 0x736A51291809, 78, 0x2000139F000257F00200A00100100D00C00100900200018AF008001000128F0060001BBF000126F00600E0010060004E5F400000),
  (7, 7, 0x736A511F180E09, 97, 0x2000139F000257F00200A0020001A3F00900200018AF000209F0001A5F00100D00C0010004E3F001008001000128F0060001BBF0004E4F00600E0060060004E5F00013DF4000000),
  (3, 3, 0x7E502A, 21, 0x200C00A001001000257F400),
  (4, 4, 0x7350302A, 34, 0x200C0004E3F00200A001001000257F00D0014000),
  (4, 4, 0x7E501F0F, 34, 0x200C00A00200D001001000257F0004E4F0014000),
  (5, 5, 0x7350301F0F, 47, 0x200C0004E3F00200A0020001A1F0001A5F001000257F00D0010004E4F00140000),
  (4, 4, 0x7E50230E, 34, 0x200C00A00200D001001000257F0004E6F0014000),
  (5, 5, 0x735030230E, 47, 0x200C0004E3F00200A0020001A1F0001A5F001000257F00D0010004E6F00140000),
  (3, 3, 0x7F5029, 21, 0x200C00A001001000257F400),
  (4, 4, 0x73503429, 34, 0x200C0004E3F00200A001001000257F00D0014000),
  (4, 4, 0x7F501F0E, 34, 0x200C00A00200D001001000257F0004E4F0014000),
  (5, 5, 0x7350341F0E, 47, 0x200C0004E3F00200A0020001A1F0001A5F001000257F00D0010004E4F00140000),
  (4, 4, 0x74503029, 34, 0x200C0004E6F00200A001001000257F00D0014000),
  (5, 5, 0x7450301F0E, 47, 0x200C0004E5F00200A0020001A1F0001A5F001000257F00D0010004E3F00140000),
  (4, 4, 0x7E502903, 28, 0x200C00A001001000257F0004E8F0004EEF4000),
  (5, 5, 0x7350302903, 44, 0x200C0004E3F00200A001001000257F00D0010004E5F0004E8F0004EEF40000),
  (5, 5, 0x7E501F0E03, 44, 0x200C00A00200D001001000257F0004E4F0010004E8F0004ECF0004EEF40000),
  (6, 6, 0x7350301F0E03, 60, 0x200C0004E3F00200A0020001A1F0001A5F001000257F00D0010004E4F0010004E6F0004E8F0004ECF0004EEF400000),
  (5, 5, 0x7E50291809, 59, 0x200C00A001001000257F009002008001000139F00200600C00E0010060004E6F40000),
  (6, 6, 0x735030291809, 78, 0x200C0004E3F00200A001001000257F00D00100900200B008001000128F00600C000139F00600E0010060004E6F400000),
  (6, 6, 0x7E501F180E09, 78, 0x200C00A002009002000209F00D001001000257F0004E4F001008001000139F00200600C00E0060060004E6F00013DF400000),
  (7, 7, 0x7350301F180E09, 97, 0x200C0004E3F00200A0020001A1F00900200B000209F0001A5F001000257F00D0010004E4F001008001000128F00600C000139F00600E0060060004E6F00013DF4000000),
  (4, 4, 0x51302A15, 37, 0x44023EF44C44144D44144C40244B4024014424430),
  (5, 5, 0x51301F150F, 50, 0x44023EF4401A3F4401A1F44C40244B40240A44244C44144D4414404E3F44144403),
  (5, 5, 0x513023150E, 50, 0x44023EF4401A3F4401A1F44C40244B40240A44244C44144D4414404E4F44144403),
  (4, 4, 0x51342915, 37, 0x44023EF44C44144D44144C4024464024014424430),
  (5, 5, 0x51341F150E, 50, 0x44023EF4401A3F4401A1F44C40244640240A44244C44144D4414404E3F44144403),
  (5, 5, 0x5130291503, 47, 0x44023EF44C44144D44144C40244B402401442440108F4404E4F4404E7F44304),
  (6, 6, 0x51301F150E03, 63, 0x44023EF4401A3F4401A1F44C40244B40240A44244C44144D4414404E3F441440108F4404E4F4404E6F4404E7F444034),
  (6, 6, 0x57301F18150E, 81, 0x440139F44644E4464401A1F44644C44B440209F446402440139F40240A44244940244013DF44144D441440126F441448441444407),
  (6, 6, 0x513029181509, 81, 0x44023EF44C44144D44144018AF44B44844144C402440139F402401442449402440126F446440139F44644E4414464404E5F447404),
  (7, 7, 0x51301F18150E09, 100, 0x44023EF4401A3F4401A1F44018AF44B440209F44C402440139F40240A44244940244C44144D4414404E3F4414484414404E4F446440139F44644E4464464404E5F44013DF4444074),
  (3, 3, 0x7E512A, 21, 0x257F00200A00100C001400),
  (4, 4, 0x7351302A, 37, 0x257F0020004E3F00200023EF00A00100C00100D0014000),
  (4, 4, 0x7E511F0F, 37, 0x257F00200A0020001A3F00D00100C0010004E4F0014000),
  (5, 5, 0x7351301F0F, 53, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F0001A5F00C00100D0010004E4F00140000),
  (5, 5, 0x7E511F1E14, 62, 0x257F00200A0020001A3F00900200C000107F000209F000209F00B00200C00800E0080080004E4F40000),
  (6, 6, 0x7351301F1E14, 84, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F00900200C000107F00B000002F000209F000209F000128F00C00800B00800E0080080004E4F400000),
  (4, 4, 0x7E51290A, 34, 0x257F00200A00100C00100B00018AF0004E8F0014000),
  (5, 5, 0x735130290A, 53, 0x257F0020004E3F00200023EF00A00100C00100D00100018CF00018AF00B0004E8F00140000),
  (5, 5, 0x7E51291814, 62, 0x257F00200A00200C00E00900200018AF000209F000209F000139F00200C00600E0060060004E4F40000),
  (6, 6, 0x735130291814, 84, 0x257F0020004E3F00200023EF00A00200C00E0001BBF00E00900200018AF00B000209F000209F000128F00C006000139F00600E0060060004E4F400000),
  (6, 6, 0x8A51301F1814, 78, 0xC0020001BBF00200023EF00A0020001A3F0001A1F00900200018AF00B000209F000128F00200C006000139F00600E0060060001A5F700000),
  (4, 4, 0x7E51280E, 37, 0x257F00200A00200018AF00D00100C0010004EDF0014000),
  (5, 5, 0x735130280E, 53, 0x257F0020004E3F00200023EF00A00200018AF00B0001A5F00C00100D0010004EDF00140000),
  (5, 5, 0x7B51301F0E, 56, 0x257F00200B00200023EF00A0020001A3F0001A1F0001A5F00100C00100D00100018CF00140000),
  (5, 5, 0x7E511F0E0A, 53, 0x257F00200A0020001A3F00D00100C0010004EAF00100B00018AF0004E5F0004EEF00140000),
  (6, 6, 0x7351301F0E0A, 72, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F0001A5F00C00100D0010004EAF0010004E4F00018AF00B0004E5F0004EEF001400000),
  (6, 6, 0x7E511F18140E, 81, 0x257F00200A0020001A3F00900200018AF000209F000139F00200C00600E0060060004E4F0001BBF00200C00013DF0004EAF00E0004EEF000107F400000),
  (7, 7, 0x7351301F18140E, 103, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F00900200018AF00B000209F000128F00C006000139F00600E0060060004E4F0004E9F00C00013DF0001BBF000139F0004EAF00E0004EEF000107F4000000),
  (5, 5, 0x7E571F1814, 62, 0x139F00200A00200E000224F009002000107F00013DF000209F00D00100013DF00100E00100800140000),
  (6, 6, 0x7357301F1814, 84, 0x257F0020004E3F002000139F0001BBF00A00200E000224F0001A1F009002000107F00013DF00B000209F0001A5F00013DF00100D00100E001008001400000),
  (6, 6, 0x7951301F1814, 78, 0x257F002000139F00200023EF00A0020001A3F0001A1F00900200018AF00B000209F000128F00100C00100D00100E001008001400000),
  (6, 6, 0x7E511F181409, 81, 0x257F00200A0020001A3F00900200018AF000209F00D00100C00100E001008001000139F0020004E5F00013DF00E000224F000107F00013DF400000),
  (7, 7, 0x7351301F181409, 103, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F00900200018AF00B000209F0001A5F00C00100D00100E0010080010004E4F0004E5F00013DF000139F0001BBF00E000224F000107F00013DF4000000),
  (4, 4, 0x8F7E5129, 22, 0x257F00200A00100C0010400),
  (5, 5, 0x8F73513029, 38, 0x257F0020004E3F00200023EF00A00100C00100D00104000),
  (5, 5, 0x8F7E511F0E, 38, 0x257F00200A0020001A3F00D00100C0010004E4F00104000),
  (6, 6, 0x8F7351301F0E, 54, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F0001A5F00C00100D0010004E4F001040000),
  (4, 4, 0x7E78511F, 37, 0x2001000257F002000257F00100A002000209F0010001A3F047AF000),
  (5, 5, 0x787351301F, 50, 0x257F001000257F00200D0010004E3F00200023EF000209F00100A0020001A3F0001A1F03000),
  (3, 3, 0x7E6B51, 21, 0x2001000257F002000257F00103FBF00),
  (4, 4, 0x736B5130, 37, 0x2001000257F002000257F0010004E3F00200D00100023EF3000),
  (2, 2, 0x8860, 8, 0xA00140),
  (3, 3, 0x736160, 21, 0x4E3F00200A00100D001400),
  (3, 3, 0x7E6051, 15, 0xA0010004E4F002400),
  (3, 3, 0x856030, 21, 0xA0010004E5F00200D001400),
  (4, 4, 0x73605130, 31, 0xA0010004E3F0020004E4F00200D0010004E5F4000),
  (3, 3, 0x88512A, 15, 0xA0010004E7F001400),
  (4, 4, 0x7361512A, 34, 0x4E3F00200023EF00200A00100D0010004E7F0014000),
  (4, 4, 0x7361302A, 34, 0x257F00200023EF00200A00100D00100D0014000),
  (3, 3, 0x512A0D, 21, 0x44C44144C402401442403FBF0),
  (4, 3, 0x7E512A, 30, 0x4E6F0257F0257F02C20ADA02110C04E9FC00257F11404E3F00528F004EDF),
  (4, 4, 0x7E73512A, 34, 0x257F00B000257F00C00D001000209F00100C0014400),
  (4, 4, 0x7E51302A, 31, 0x257F00200023EF00A00100C00100D0014000),
  (4, 4, 0x8551302A, 31, 0x4E9F00200023EF00A0010004EBF00100D0014000),
  (5, 4, 0x7351302A, 52, 0x4E3F0257F0257F02C2004E4F04E5F04E6F02B2004E8F04E9F023EF0A0209FA02110C04EBFC00257F110BDD00002F1140518F0052BF00536F004F0F),
  (4, 4, 0x7E512A1F, 31, 0x257F00200A00100C00100A0020001A3F4000),
  (5, 5, 0x7351302A1F, 50, 0x257F0020004E3F00200023EF00A00100C00100D00100A0020001A3F0001A1F40000),
  (4, 4, 0x7E512A0F, 34, 0x257F00200A00200C000209F00B00200C000257F4000),
  (5, 5, 0x7351302A0F, 53, 0x257F0020004E3F00200023EF00A00200C000209F00B000209F0001A5F00C000257F00B000002F40000),
  (3, 3, 0x88591F, 21, 0xD00100A0020004F4F001400),
  (4, 4, 0x7361591F, 37, 0x4E3F00200023EF00100D00100A0020001A1F0004F4F0014000),
  (4, 4, 0x7E59511F, 31, 0xD0010004E4F00200A0020004F4F0010001A3F4000),
  (4, 4, 0x8559301F, 37, 0xC0010004E5F00200D00100A0020004F4F0010001A1F4000),
  (5, 5, 0x735951301F, 50, 0x1A5F0010004E3F0020004E4F00200D0010004E5F00A0020004F4F0010001A3F0001A1F40000),
  (5, 5, 0x8C7351301F, 50, 0xC001000257F00C00D0010001BFF00B00023EF000209F001000209F000001F0001A3F0001A1F34000),
  (5, 5, 0x8C51301F0F, 50, 0xC00200B00200023EF00A0020001A3F0001A1F00C000257F00B000002F0001A5F000209F30000),
  (4, 4, 0x73613D0F, 37, 0x257F00200A0020001A1F000209F0001A5F00D00100D0014000),
  (5, 5, 0x73513D300F, 50, 0x257F00200A0020001A3F000223F0020004E3F0001A5F00C00100D00100D00140000),
  (4, 4, 0x735C3D0F, 37, 0xA00200A0020001A1F00B0001A5F00C00100D0014000),
  (5, 5, 0x73513D1F0F, 50, 0x257F00200A00200023EF00A0020004E3F0001A5F00C00100D0010001A1F00140000),
  (3, 3, 0x885C0F, 21, 0xA00200D0010004FFF001400),
  (4, 4, 0x73615C0F, 37, 0x4E3F00200A0020001A1F00B0001A5F00D0010004FFF0014000),
  (4, 4, 0x7E5C510F, 34, 0xA0020004E4F00200D0010004FFF0010001A3F0014000),
  (4, 4, 0x855C300F, 37, 0xA0020004E5F0020001A1F0001A3F0010004FFF00100D0014000),
  (5, 5, 0x735C51300F, 50, 0xA0020004E3F0020004E4F0020001A1F0004E5F0001A5F0004FFF0010001A3F00100D00140000),
  (4, 4, 0x7E5C1F0F, 34, 0xA00200A00200D00100C0010001A3F0014000),
  (5, 5, 0x735C301F0F, 50, 0xA0020004E3F00200023EF00A0020004EAF0001A5F00C00100D0010001A3F00140000),
  (4, 4, 0x88511F0F, 31, 0xA0020004E9F00D0010004F4F001000501F0014000),
  (5, 5, 0x7361511F0F, 50, 0x4E3F00200023EF00200A0020001A1F0004E9F0001A5F00D0010004F4F001000501F00140000),
  (5, 5, 0x7361301F0F, 50, 0x257F00200023EF00200A0020001A3F0004EFF0001A5F00D00100D001000501F00140000),
  (4, 4, 0x511F0F0D, 37, 0x4401A3F44C441440501F44144C40240A44244140244047AF0),
  (5, 4, 0x7E511F0F, 52, 0x4E6F0257F0257F02C20A0209FA020001F2004E8F04EBF01A3F0BDD02110C04F6FC00257F11004FAF04FCF0501F00209F11404E3F00545F0055BF0050EF),
  (5, 5, 0x7E73511F0F, 53, 0x257F00B000257F00C000209F00B000209F000001F0001A3F00D0010001BFF00C001000501F00144000),
  (5, 5, 0x7E51301F0F, 50, 0x257F00200023EF00A0020001A3F000223F00D00100C00100D001000501F00140000),
  (5, 5, 0x8551301F0F, 50, 0x4E9F00200023EF00A0020004EDF0001A1F0001A5F0010004F8F00100D001000501F00140000),
  (6, 5, 0x7351301F0F, 74, 0x4E3F0257F0257F02C2004E4F04E5F04E6F02B2004E8F04E9F023EF0A0209FA020001F2004EBF04EDF01A3F004F2F04F4F01A1F004F6F04F7F01A5F0C04F8FC00257F110BDD00002F11004FDF04FFF0501F00209F1140536F00548F00554F0055EF00511F),
  (4, 4, 0x7E51290F, 40, 0x257F00200A00200C000209F00B00200C00600052EF0064000),
  (5, 5, 0x735130290F, 59, 0x257F0020004E3F00200023EF00A00200C000209F00B000209F0001A5F00C00600B00600052EF00640000),
  (5, 5, 0x8A51301F0F, 56, 0xC00200B00200023EF00A0020001A3F0001A1F0001A5F00200C00600B0060001A5F00630000),
  (4, 4, 0x7E512A0E, 34, 0x257F00200A00200C00600B00200C000257F4000),
  (5, 5, 0x7351302A0E, 53, 0x257F0020004E3F00200023EF00A00200C00600B0060001A5F00C000257F00B000002F40000),
  (5, 5, 0x8C51301F0E, 50, 0xC00200B00200023EF00A0020001A3F0001A1F00C000257F00B000002F0001A5F000209F30000),
  (5, 5, 0x7E511F0F0E, 56, 0x257F00200A0020001A3F00B00200C0060004E5F00600B00200C000257F0004E8F000209F40000),
  (6, 6, 0x7351301F0F0E, 75, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F0004E4F00C00600B0060004E5F0060004E7F00C000257F00B000002F0004E8F000209F400000),
  (4, 4, 0x7E51230F, 37, 0x257F00200A0020001A3F00D00100C001000536F0014000),
  (5, 5, 0x735130230F, 53, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F0001A5F00C00100D001000536F00140000),
  (5, 5, 0x7451301F0F, 56, 0x257F00200010BF00200023EF00A0020001A3F0001A1F0001A5F00100C00100D00100010FF00140000),
  (4, 4, 0x7E512A03, 28, 0x257F00200A00100C00100010BF00010DF4000),
  (5, 5, 0x7351302A03, 47, 0x257F0020004E3F00200023EF00A00100C00100D00100010FF00010DF00010BF40000),
  (5, 5, 0x7E511F0F03, 47, 0x257F00200A0020001A3F00D00100C0010004E4F00100010BF00010DF0004E7F40000),
  (6, 6, 0x7351301F0F03, 66, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F0001A5F00C00100D0010004E4F0010004E6F00010DF00010BF0004E7F400000),
  (4, 4, 0x7E6F510E, 34, 0x200A000257F00200D00100100600C0014000),
  (5, 5, 0x736F51300E, 47, 0x200A000257F0020004E3F00200023EF0001A5F00100600C00100D00140000),
  (4, 4, 0x7E512A23, 31, 0x257F00200A00100C00100A0020001A3F4000),
  (5, 5, 0x7351302A23, 50, 0x257F0020004E3F00200023EF00A00100C00100D00100A0020001A3F0001A1F40000),
  (3, 3, 0x885823, 21, 0xD00100A002000522F001400),
  (4, 4, 0x73615823, 37, 0x4E3F00200023EF00100D00100A0020001A1F000522F0014000),
  (4, 4, 0x7E585123, 31, 0xD0010004E4F00200A002000522F0010001A3F4000),
  (4, 4, 0x85583023, 37, 0xC0010004E5F00200D00100A002000522F0010001A1F4000),
  (5, 5, 0x7358513023, 50, 0x1A5F0010004E3F0020004E4F00200D0010004E5F00A002000522F0010001A3F0001A1F40000),
  (5, 5, 0x8A73513023, 50, 0xC001000257F00C00D0010001BFF00B00023EF000209F001000209F0060001A3F0001A1F34000),
  (5, 5, 0x8A5130230E, 50, 0xC00200B00200023EF00A0020001A3F0001A1F00C000257F00B000002F0001A5F00630000),
  (4, 4, 0x73613E0E, 37, 0x257F00200A0020001A1F0060001A5F00D00100D0014000),
  (5, 5, 0x73513E300E, 50, 0x257F00200A0020001A3F000223F0020004E3F0001A5F00C00100D00100D00140000),
  (4, 4, 0x735D3E0E, 37, 0xA00200A0020001A1F00B0001A5F00C00100D0014000),
  (5, 5, 0x73513E230E, 50, 0x257F00200A00200023EF00A0020004E3F0001A5F00C00100D0010001A1F00140000),
  (3, 3, 0x885D0E, 21, 0xA00200D00100052DF001400),
  (4, 4, 0x73615D0E, 37, 0x4E3F00200A0020001A1F0060001A5F00D00100052DF0014000),
  (4, 4, 0x7E5D510E, 34, 0xA0020004E4F00200D00100052DF0010001A3F0014000),
  (4, 4, 0x855D300E, 37, 0xA0020004E5F0020001A1F0001A3F00100052DF00100D0014000),
  (5, 5, 0x735D51300E, 50, 0xA0020004E3F0020004E4F0020001A1F0004E5F0001A5F00052DF0010001A3F00100D00140000),
  (4, 4, 0x7E5D230E, 34, 0xA00200A00200D00100C0010001A3F0014000),
  (5, 5, 0x735D30230E, 50, 0xA0020004E3F00200023EF00A0020004EAF0001A5F00C00100D0010001A3F00140000),
  (4, 4, 0x8851230E, 31, 0xA0020004E9F00D0010004F4F00100052FF0014000),
  (5, 5, 0x736151230E, 50, 0x4E3F00200023EF00200A0020001A1F0004E9F0001A5F00D0010004F4F00100052FF00140000),
  (5, 5, 0x736130230E, 50, 0x257F00200023EF00200A0020001A3F0004EFF0001A5F00D00100D00100052FF00140000),
  (4, 4, 0x51230E0D, 37, 0x4401A3F44C44144052FF44144C40240A44244140244047AF0),
  (5, 4, 0x7E51230E, 52, 0x4E6F0257F0257F02C20A0209FA0262004E8F04EBF01A3F0BDD02110C04F6FC00257F1100508F04FAF052FF0611404E3F00571F004FCF00598F),
  (5, 5, 0x7E7351230E, 53, 0x257F00B000257F00C000209F006000209F0060001A3F00D0010001BFF00C00100052FF00144000),
  (5, 5, 0x7E5130230E, 50, 0x257F00200023EF00A0020001A3F000223F00D00100C00100D00100052FF00140000),
  (5, 5, 0x855130230E, 50, 0x4E9F00200023EF00A0020004EDF0001A1F0001A5F0010004F8F00100D00100052FF00140000),
  (6, 5, 0x735130230E, 74, 0x4E3F0257F0257F02C2004E4F04E5F04E6F02B2004E8F04E9F023EF0A0209FA0262004EBF04EDF01A3F004F2F04F4F01A1F004F6F04F7F01A5F0C04F8FC00257F110BDD00002F110050BF04FDF052FF061140563F00574F00581F004FFF0059BF),
  (4, 4, 0x7E512923, 37, 0x257F00200A00100C00100A0020001A3F00055CF0014000),
  (5, 5, 0x7351302923, 56, 0x257F0020004E3F00200023EF00A00100C00100D00100A0020001A3F0001A1F00055CF00140000),
  (5, 5, 0x73513D230E, 56, 0x257F00200A00200023EF00A002000108F0001A1F0060001A5F00C00100D0010001A1F00140000),
  (4, 4, 0x735C3E0E, 37, 0xA00200A0020001A1F0060001A5F00C00100D0014000),
  (4, 4, 0x7E5C230E, 40, 0xA00200A0020001A3F00600D00100C0010001A3F0014000),
  (5, 5, 0x735C30230E, 56, 0xA0020004E3F00200023EF00A0020001A3F0060004E4F0001A5F00C00100D0010001A3F00140000),
  (5, 5, 0x73513E1F0E, 50, 0x257F00200A00200023EF00A0020004E5F0001A5F00C00100D0010001A1F00140000),
  (5, 5, 0x7E51231F0E, 53, 0x257F00200A002000108F00A0020004E5F00D00100C001000536F0010004E9F00140000),
  (6, 6, 0x735130231F0E, 72, 0x257F0020004E3F00200023EF00A002000108F0004E4F00A0020004E5F0004E8F0001A5F00C00100D001000536F0010004E9F001400000),
  (5, 5, 0x735134230E, 56, 0x257F00200010FF00200023EF00A0020001A3F0001A1F00B0001A5F00C00100D00100010BF00140000),
  (4, 4, 0x7E55230E, 40, 0x257F00200A0020001A3F000209F00D00100C00100010DF0014000),
  (5, 5, 0x735530230E, 56, 0x257F0020004E3F00200023EF00A0020001A3F000209F0001A1F0001A5F00C00100D00100010DF00140000),
  (5, 5, 0x7E51230E03, 47, 0x257F00200A0020001A3F00D00100C001000511F00100010FF0004E4F000514F40000),
  (6, 6, 0x735130230E03, 66, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F0001A5F00C00100D001000511F00100010FF0004E4F0004E6F000514F400000),
  (4, 4, 0x73695129, 34, 0x2006000257F00200A00100100D00C0014000),
  (5, 5, 0x7369511F0E, 47, 0x2006000257F00200A0020001A3F0001A5F00100D00C0010004E3F00140000),
  (3, 3, 0x7F6C51, 21, 0x2001000257F002000257F00103FBF00),
  (4, 4, 0x736C5134, 37, 0x2001000257F002000257F0010004E3F00200D00100023EF3000),
  (2, 2, 0x895F, 8, 0xA00140),
  (3, 3, 0x73625F, 21, 0x4E3F00200A00100D001400),
  (3, 3, 0x7F5F51, 15, 0xA0010004E4F002400),
  (3, 3, 0x855F34, 21, 0xA0010004E5F00200D001400),
  (4, 4, 0x735F5134, 31, 0xA0010004E3F0020004E4F00200D0010004E5F4000),
  (3, 3, 0x895129, 15, 0xA0010004E7F001400),
  (4, 4, 0x73625129, 34, 0x4E3F00200023EF00200A00100D0010004E7F0014000),
  (4, 4, 0x73623429, 34, 0x257F00200023EF00200A00100D00100D0014000),
  (3, 3, 0x51290C, 21, 0x44C44144C402401442403FBF0),
  (4, 3, 0x7F5129, 30, 0x4E6F0257F0257F02C20ADA02110C04E9FC00257F11404E3F0058FF004EDF),
  (4, 4, 0x7F735129, 34, 0x257F006000257F00C00D001000209F00100C0014400),
  (4, 4, 0x7F513429, 31, 0x257F00200023EF00A00100C00100D0014000),
  (4, 4, 0x85513429, 31, 0x4E9F00200023EF00A0010004EBF00100D0014000),
  (5, 4, 0x73513429, 52, 0x4E3F0257F0257F02C2004E4F04E5F04E6F0262004E8F04E9F023EF0A0209FA02110C04EBFC00257F110BDD061140582F00592F004F3F004F0F),
  (4, 4, 0x7F51291F, 31, 0x257F00200A00100C00100A0020001A3F4000),
  (5, 5, 0x735134291F, 50, 0x257F0020004E3F00200023EF00A00100C00100D00100A0020001A3F0001A1F40000),
  (4, 4, 0x7F51290E, 34, 0x257F00200A00200C000209F00B00200C000257F4000),
  (5, 5, 0x735134290E, 53, 0x257F0020004E3F00200023EF00A00200C000209F00B0060001A5F00C000257F00B00640000),
  (3, 3, 0x89581F, 21, 0xD00100A0020004F4F001400),
  (4, 4, 0x7362581F, 37, 0x4E3F00200023EF00100D00100A0020001A1F0004F4F0014000),
  (4, 4, 0x7F58511F, 31, 0xD0010004E4F00200A0020004F4F0010001A3F4000),
  (4, 4, 0x8558341F, 37, 0xC0010004E5F00200D00100A0020004F4F0010001A1F4000),
  (5, 5, 0x735851341F, 50, 0x1A5F0010004E3F0020004E4F00200D0010004E5F00A0020004F4F0010001A3F0001A1F40000),
  (5, 5, 0x8A7351341F, 50, 0xC001000257F00C00D0010001BFF00600023EF000209F001000209F000001F0001A3F0001A1F34000),
  (5, 5, 0x8A51341F0E, 50, 0xC00200B00200023EF00A0020001A3F0001A1F00C000257F00B0060001A5F000209F30000),
  (4, 4, 0x73623E0E, 37, 0x257F00200A0020001A1F000209F0001A5F00D00100D0014000),
  (5, 5, 0x73513E340E, 50, 0x257F00200A0020001A3F000223F0020004E3F0001A5F00C00100D00100D00140000),
  (3, 3, 0x895C0E, 21, 0xA00200D0010004FDF001400),
  (4, 4, 0x73625C0E, 37, 0x4E3F00200A0020001A1F0060001A5F00D0010004FDF0014000),
  (4, 4, 0x7F5C510E, 34, 0xA0020004E4F00200D0010004FDF0010001A3F0014000),
  (4, 4, 0x855C340E, 37, 0xA0020004E5F0020001A1F0001A3F0010004FDF00100D0014000),
  (5, 5, 0x735C51340E, 50, 0xA0020004E3F0020004E4F0020001A1F0004E5F0001A5F0004FDF0010001A3F00100D00140000),
  (4, 4, 0x7F5C1F0E, 34, 0xA00200A00200D00100C0010001A3F0014000),
  (5, 5, 0x735C341F0E, 50, 0xA0020004E3F00200023EF00A002000512F0001A5F00C00100D0010001A3F00140000),
  (4, 4, 0x89511F0E, 31, 0xA0020004E9F00D0010004F2F0010004FFF0014000),
  (5, 5, 0x7362511F0E, 50, 0x4E3F00200023EF00200A0020001A1F0004E9F0001A5F00D0010004F2F0010004FFF00140000),
  (5, 5, 0x7362341F0E, 50, 0x257F00200023EF00200A0020001A3F0004EDF0001A5F00D00100D0010004FFF00140000),
  (4, 4, 0x511F0E0C, 37, 0x4401A3F44C4414404FFF44144C40240A44244140244047AF0),
  (5, 4, 0x7F511F0E, 52, 0x4E6F0257F0257F02C20A0209FA020001F2004E8F04EBF01A3F0BDD02110C04F4FC00257F11004F8F04FAF04FFF00209F11404E3F005AAF005C4F005D3F),
  (5, 5, 0x7F73511F0E, 53, 0x257F006000257F00C000209F006000209F000001F0001A3F00D0010001BFF00C0010004FFF00144000),
  (5, 5, 0x7F51341F0E, 50, 0x257F00200023EF00A0020001A3F000223F00D00100C00100D0010004FFF00140000),
  (5, 5, 0x8551341F0E, 50, 0x4E9F00200023EF00A0020004EDF0001A1F0001A5F0010004F6F00100D0010004FFF00140000),
  (6, 5, 0x7351341F0E, 74, 0x4E3F0257F0257F02C2004E4F04E5F04E6F0262004E8F04E9F023EF0A0209FA020001F2004EBF04EDF01A3F00518F04F2F01A1F004F4F04F5F01A5F0C04F6FC00257F110BDD0611004FBF04FDF04FFF00209F114059EF005ADF0050FF005C7F005D6F),
  (4, 4, 0x73613429, 40, 0x257F00200023EF00200023EF00600A00100D00100D0014000),
  (4, 4, 0x7E513429, 37, 0x257F002000505F00200023EF00A00100C00100D0014000),
  (4, 4, 0x7F513029, 31, 0x257F00200023EF00A00100C00100D0014000),
  (5, 5, 0x7351343029, 53, 0x257F0020004E3F002000108F0004E4F0020004E5F00A00100C00100D00100D00140000),
  (5, 5, 0x73513D340E, 56, 0x257F00200A0020001A3F000223F002000108F0001A1F0060001A5F00C00100D00100D00140000),
  (5, 5, 0x7361341F0E, 56, 0x257F00200023EF00200023EF00600A0020001A3F000538F0001A5F00D00100D0010004E7F00140000),
  (5, 5, 0x7E51341F0E, 56, 0x257F0020004EDF00200023EF00A0020001A3F000223F00D00100C00100D0010004E7F00140000),
  (5, 5, 0x7F51301F0E, 50, 0x257F00200023EF00A0020001A3F000223F00D00100C00100D0010004E7F00140000),
  (6, 6, 0x735134301F0E, 72, 0x257F0020004E3F002000108F0004E4F0020004E5F00A0020001A3F00053AF0004E6F0001A5F00C00100D00100D0010004E7F001400000),
  (4, 4, 0x73553429, 40, 0x257F002000112F00200023EF00B00A00100C00100D0014000),
  (5, 5, 0x7355341F0E, 56, 0x257F002000112F00200023EF00B00A0020001A3F0001A1F0001A5F00C00100D0010004E3F00140000),
  (4, 4, 0x74513429, 37, 0x257F00200050FF00200023EF00A00100C00100D0014000),
  (5, 5, 0x7451341F0E, 53, 0x257F0020004F3F00200023EF00A0020001A3F0001A1F0001A5F00C00100D0010004E3F00140000),
  (4, 4, 0x7F512903, 28, 0x257F00200A00100C001000112F00010BF4000),
  (5, 5, 0x7351342903, 47, 0x257F0020004E3F00200023EF00A00100C00100D0010004E5F0004E7F00010BF40000),
  (5, 5, 0x7F511F0E03, 47, 0x257F00200A0020001A3F00D00100C0010004E4F001000112F00010FF00010BF40000),
  (6, 6, 0x7351341F0E03, 66, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F0001A5F00C00100D0010004E4F0010004E6F0004E8F000526F00010BF400000),
  (3, 3, 0x7E5F55, 21, 0xA00100051EF00200C001400),
  (3, 3, 0x865F30, 21, 0xA00100051FF00200D001400),
  (4, 4, 0x735F5530, 37, 0xA0010004E3F00200C0010004E4F00200D00100051FF4000),
  (3, 3, 0x885529, 21, 0x257F00200A00100058EF001400),
  (4, 4, 0x73615529, 40, 0x4E3F00200023EF00200023EF00600A00100D00100058EF0014000),
  (4, 4, 0x7E555129, 34, 0x51EF0020004E4F00200A00100058EF0010004E7F0014000),
  (4, 4, 0x85553029, 37, 0x257F0020004E5F00200023EF00A00100058EF00100D0014000),
  (4, 4, 0x86513029, 31, 0x520F00200023EF00A0010004E8F00100D0014000),
  (5, 5, 0x7355513029, 53, 0x4E3F0020004E4F0020004E5F002000520F0004E6F00A00100058FF0010004E8F00100D00140000),
  (4, 4, 0x7E58551F, 37, 0xD001000515F00200C00100A0020004EBF0010001A3F4000),
  (4, 4, 0x8658301F, 37, 0xC001000516F00200D00100A0020004EBF0010001A1F4000),
  (5, 5, 0x735855301F, 56, 0x1A5F0010004E3F00200C0010004E4F00200D001000516F00A0020004EBF0010001A3F0001A1F40000),
  (4, 4, 0x7E5C550E, 40, 0xA00200050FF0020001A3F00600D0010004EEF0010001A3F0014000),
  (4, 4, 0x865C300E, 37, 0xA002000510F0020001A1F0001A3F0010004EEF00100D0014000),
  (5, 5, 0x735C55300E, 56, 0xA0020004E3F0020001A3F0060004E4F0020001A1F000510F0001A5F0004EEF0010001A3F00100D00140000),
  (4, 4, 0x88551F0E, 37, 0x257F00200A00200054FF00D001000588F0010004EEF0014000),
  (5, 5, 0x7361551F0E, 56, 0x4E3F00200023EF00200023EF00600A0020001A1F00054FF0001A5F00D001000588F0010004EEF00140000),
  (5, 5, 0x7E55511F0E, 53, 0x50DF0020004E4F00200A00200054FF0004E7F00D001000588F0010004EAF0010004EEF00140000),
  (5, 5, 0x8555301F0E, 56, 0x257F0020004E5F00200023EF00A00200054FF0001A1F0001A5F001000588F00100D0010004EEF00140000),
  (5, 5, 0x8651301F0E, 50, 0x50FF00200023EF00A0020004E8F0001A1F0001A5F0010004EBF00100D0010004EEF00140000),
  (6, 6, 0x735551301F0E, 72, 0x4E3F0020004E4F0020004E5F00200050FF0004E6F00A002000550F0004E8F0001A1F0001A5F000589F0010004EBF00100D0010004EEF001400000),
  (4, 4, 0x7E552903, 28, 0x257F00200A00100C001000112F00010DF4000),
  (5, 5, 0x7355302903, 47, 0x257F0020004E3F00200023EF00A00100C00100D001000112F000500F00010DF40000),
  (5, 5, 0x7E551F0E03, 47, 0x257F00200A0020001A3F00D00100C0010004E4F001000112F00053DF00010DF40000),
  (6, 6, 0x7355301F0E03, 66, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F0001A5F00C00100D0010004E4F001000112F000501F00053DF00010DF400000),
  (4, 4, 0x51302913, 37, 0x44023EF44C44144D44144C40244B4024014424430),
  (5, 5, 0x51301F130E, 50, 0x44023EF4401A3F4401A1F44C40244B40240A44244C44144D4414404E3F44144403),
  (4, 4, 0x746C5130, 37, 0x2001000257F002000257F00100053BF00200D00100023EF3000),
  (3, 3, 0x74615F, 21, 0x53AF00200A00100D001400),
  (4, 4, 0x745F5130, 31, 0xA0010004FEF002000539F00200D0010004E3F4000),
  (4, 4, 0x74615129, 34, 0x537F00200023EF00200A00100D0010004E4F0014000),
  (4, 4, 0x74613029, 34, 0x257F00200023EF00200A00100D00100D0014000),
  (4, 4, 0x7F745129, 34, 0x257F00B000257F00C00D001000209F00100C0014400),
  (5, 4, 0x74513029, 52, 0x4FCF0257F0257F02C200512F04E3F0536F02B2004E4F04E5F023EF0A0209FA02110C04E6FC00257F110BDD00002F11404EAF005DFF005F0F004E8F),
  (5, 5, 0x745130291F, 50, 0x257F002000532F00200023EF00A00100C00100D00100A0020001A3F0001A1F40000),
  (5, 5, 0x745130290E, 53, 0x257F002000531F00200023EF00A00200C000209F00B000209F0001A5F00C000257F00B000002F40000),
  (4, 4, 0x7461581F, 37, 0x530F00200023EF00100D00100A0020001A1F0004EAF0014000),
  (5, 5, 0x745851301F, 50, 0x1A5F0010004FDF00200052FF00200D0010004E3F00A0020004EAF0010001A3F0001A1F40000),
  (5, 5, 0x8C7451301F, 50, 0xC001000257F00C00D0010001BFF00B00023EF000209F001000209F000001F0001A3F0001A1F34000),
  (4, 4, 0x74613D0E, 37, 0x257F00200A0020001A1F000209F0001A5F00D00100D0014000),
  (5, 5, 0x74513D300E, 50, 0x257F00200A0020001A3F000223F0020004E3F0001A5F00C00100D00100D00140000),
  (4, 4, 0x745C3D0E, 37, 0xA00200A0020001A1F00B0001A5F00C00100D0014000),
  (5, 5, 0x74513D1F0E, 50, 0x257F00200A00200023EF00A0020004E3F0001A5F00C00100D0010001A1F00140000),
  (4, 4, 0x74615C0E, 37, 0x52EF00200A0020001A1F00B0001A5F00D0010004F1F0014000),
  (5, 5, 0x745C51300E, 50, 0xA002000501F00200052DF0020001A1F0004E3F0001A5F0004F1F0010001A3F00100D00140000),
  (5, 5, 0x745C301F0E, 50, 0xA00200052BF00200023EF00A0020004E6F0001A5F00C00100D0010001A3F00140000),
  (5, 5, 0x7461511F0E, 50, 0x52AF00200023EF00200A0020001A1F0004E5F0001A5F00D0010004ECF0010004F2F00140000),
  (5, 5, 0x7461301F0E, 50, 0x257F00200023EF00200A0020001A3F0004EAF0001A5F00D00100D0010004F2F00140000),
  (5, 5, 0x7F74511F0E, 53, 0x257F00B000257F00C000209F00B000209F000001F0001A3F00D0010001BFF00C0010004F2F00144000),
  (6, 5, 0x7451301F0E, 74, 0x500F0257F0257F02C20051DF04E3F0529F02B2004E4F04E5F023EF0A0209FA020001F2004E6F04E7F01A3F004E9F04EBF01A1F0058AF04EDF01A5F0C04EEFC00257F110BDD00002F11004F0F04F1F04F2F00209F11404F9F005EEF005FFF00609F00618F),
  (4, 4, 0x7E745129, 40, 0x547F006000257F00B000257F00600D001000209F00100C0014400),
  (5, 5, 0x7473513029, 56, 0x257F006000257F00C000547F0060004E3F00B00023EF000209F001000209F00100C00100D00144000),
  (5, 5, 0x8A7451301F, 56, 0x1A5F00100C001000257F00600D0010001BFF00600023EF000209F001000209F0060001A3F0001A1F34000),
  (5, 5, 0x7E74511F0E, 59, 0x52DF006000257F00B000257F006000209F00B000209F0060001A3F00D0010001BFF00C0010004E5F00144000),
  (6, 6, 0x747351301F0E, 75, 0x257F006000257F00C00052DF0060004E3F00B00023EF000209F006000209F000001F0001A3F0001A1F0005AAF0004E4F00C00100D0010004E5F001440000),
  (5, 5, 0x7451302903, 47, 0x257F00200051DF00200023EF00A00100C00100D001000112F00051FF00010FF40000),
  (6, 6, 0x7451301F0E03, 66, 0x257F00200051CF00200023EF00A0020001A3F0001A1F0001A5F00C00100D0010004E3F001000112F00051FF00010FF00058CF400000),
  (4, 4, 0x7E6C5103, 28, 0x2001000257F002000257F001000559F000108F03FBF000),
  (5, 5, 0x736C513003, 47, 0x2001000257F002000257F0010004E3F00200D00100023EF000501F000108F000559F30000),
  (4, 4, 0x7E512A29, 34, 0x257F00200A00200C00600A00200C000257F4000),
  (5, 5, 0x7351302A29, 56, 0x257F0020004E3F00200023EF00A00200C00600B00600A00200C000257F00B000002F40000),
  (3, 3, 0x885F03, 15, 0xA00100055BF0005C8F400),
  (4, 4, 0x73615F03, 31, 0x4E3F00200A00100D001000504F00055BF0005C8F4000),
  (4, 4, 0x7E5F5103, 25, 0xA0010004E4F00200055BF0005C8F000521F4000),
  (4, 4, 0x855F3003, 31, 0xA0010004E5F00200D001000521F0005C8F00055BF4000),
  (5, 5, 0x735F513003, 44, 0xA0010004E3F0020004E4F00200D0010004E5F000506F0005C8F000521F00055BF40000),
  (4, 4, 0x88512903, 25, 0xA0010004E7F00100055BF000521F0005C8F4000),
  (5, 5, 0x7361512903, 47, 0x4E3F00200023EF00200A00100D0010004E7F001000507F00055BF000521F0005C8F40000),
  (5, 5, 0x7361302903, 47, 0x257F00200023EF00200A00100D00100D001000507F000108F000537F0005C8F40000),
  (4, 4, 0x51290D03, 28, 0x44C44144C402401442440108F4405C8F403FBF04),
  (4, 4, 0x7F7E5129, 34, 0x257F006000257F00C00D00100D00100C0014400),
  (5, 4, 0x7E512903, 44, 0x4E7F0257F0257F02C20ADA02110C04EAFC00257F110052DF04E3F055CF00514F0524F0108F0059AF04EEF05C9F404E4F00603F004F0F005DAF),
  (5, 5, 0x7E73512903, 47, 0x257F00B000257F00C00D001000209F00100C00100055CF0004F8F000108F0005C9F44000),
  (5, 5, 0x7E51302903, 44, 0x257F00200023EF00A00100C00100D00100053AF000108F00053BF0005C9F40000),
  (5, 5, 0x8551302903, 44, 0x4EAF00200023EF00A0010004ECF00100D001000525F000526F00055CF0005C9F40000),
  (6, 5, 0x7351302903, 70, 0x4E3F0257F0257F02C2004E4F04E5F04E6F02B2004E9F04EAF023EF0A0209FA02110C04ECFC00257F110BDD00002F11004F6F04FAF050CF00517F0525F0108F00530F053BF055CF0059DF04F1F05C9F405FAF00606F00618F004F3F005DDF),
  (5, 5, 0x7E51291F03, 44, 0x257F00200A00100C00100A0020001A3F00055CF000108F0005C9F00057CF40000),
  (6, 6, 0x735130291F03, 66, 0x257F0020004E3F00200023EF00A00100C00100D00100A0020001A3F0001A1F00050DF000108F00055CF0005C9F00057CF400000),
  (5, 5, 0x7E51290E03, 47, 0x257F00200A00200C000209F00B00200C000257F00055CF000108F0005A9F0005ACF40000),
  (6, 6, 0x735130290E03, 69, 0x257F0020004E3F00200023EF00A00200C000209F00B000209F0001A5F00C000257F00B000002F00050EF000108F00055CF0005A9F0005ACF400000),
  (4, 4, 0x88581F03, 31, 0xD00100A0020004F5F00100055CF0005C9F00059BF4000),
  (5, 5, 0x7361581F03, 50, 0x4E3F00200023EF00100D00100A0020001A1F0004F5F00100050FF00055CF0005C9F00059BF40000),
  (5, 5, 0x7E58511F03, 44, 0xD0010004E4F00200A0020004F5F0010001A3F00055CF0005C9F00052BF00059BF40000),
  (5, 5, 0x8558301F03, 50, 0xC0010004E5F00200D00100A0020004F5F0010001A1F00052BF0005C9F00055CF00059BF40000),
  (6, 6, 0x735851301F03, 66, 0x1A5F0010004E3F0020004E4F00200D0010004E5F00A0020004F5F0010001A3F0001A1F000511F0005C9F00052BF00055CF00059BF400000),
  (6, 6, 0x8A7351301F03, 66, 0xC001000257F00C00D0010001BFF00B00023EF000209F001000209F000001F0001A3F0001A1F0005C9F000503F000108F00055CF00059BF340000),
  (6, 6, 0x8A51301F0E03, 66, 0xC00200B00200023EF00A0020001A3F0001A1F00C000257F00B000002F0001A5F000209F0005AFF000108F00055CF00059BF0005B2F300000),
  (5, 5, 0x73613D0E03, 50, 0x257F00200A0020001A1F000209F0001A5F00D00100D001000512F000108F00059BF0005C9F40000),
  (6, 6, 0x73513D300E03, 66, 0x257F00200A0020001A3F000223F0020004E3F0001A5F00C00100D00100D001000512F000108F00059BF000547F0005C9F400000),
  (5, 5, 0x735C3D0E03, 50, 0xA00200A0020001A1F00B0001A5F00C00100D001000512F000108F000586F0005C9F40000),
  (6, 6, 0x73513D1F0E03, 66, 0x257F00200A00200023EF00A0020004E3F0001A5F00C00100D0010001A1F001000512F000108F000584F000588F0005C9F400000),
  (4, 4, 0x885C0E03, 31, 0xA00200D001000500F00100055EF00059BF0005C9F4000),
  (5, 5, 0x73615C0E03, 50, 0x4E3F00200A0020001A1F00B0001A5F00D001000500F001000513F00055EF00059BF0005C9F40000),
  (5, 5, 0x7E5C510E03, 47, 0xA0020004E4F00200D001000500F0010001A3F00100055EF00059BF000533F0005C9F40000),
  (5, 5, 0x855C300E03, 50, 0xA0020004E5F0020001A1F0001A3F001000500F00100D001000533F00059BF00055EF0005C9F40000),
  (6, 6, 0x735C51300E03, 66, 0xA0020004E3F0020004E4F0020001A1F0004E5F0001A5F000500F0010001A3F00100D001000515F00059BF000533F00055EF0005C9F400000),
  (5, 5, 0x7E5C1F0E03, 47, 0xA00200A00200D00100C0010001A3F00100055EF000108F00058CF0005C9F40000),
  (6, 6, 0x735C301F0E03, 66, 0xA0020004E3F00200023EF00A0020004EAF0001A5F00C00100D0010001A3F001000516F000108F00055EF00058CF0005C9F400000),
  (5, 5, 0x88511F0E03, 44, 0xA0020004E9F00D0010004F4F001000502F00100055EF000535F00059BF0005C9F40000),
  (6, 6, 0x7361511F0E03, 66, 0x4E3F00200023EF00200A0020001A1F0004E9F0001A5F00D0010004F4F001000502F001000517F00055EF000535F00059BF0005C9F400000),
  (6, 6, 0x7361301F0E03, 66, 0x257F00200023EF00200A0020001A3F0004EFF0001A5F00D00100D001000502F001000517F000108F000552F00059BF0005C9F400000),
  (5, 5, 0x511F0E0D03, 47, 0x4401A3F44C441440502F44144C40240A442441402440108F44059BF4405C9F44047AF04),
  (5, 5, 0x7F7E511F0E, 56, 0x257F006000257F00C000209F006000209F000001F0001A3F00D00100D00100C001000502F00144000),
  (6, 5, 0x7E511F0E03, 70, 0x4E7F0257F0257F02C20A0209FA020001F2004E9F04ECF01A3F0BDD02110C04F7FC00257F11004FBF04FDF0502F00209F110054BF04E3F055FF00532F0538F0108F0058BF0590F059CF005B8F05BFF05CAF404E4F00621F0063EF0064DF005F8F),
  (6, 6, 0x7E73511F0E03, 69, 0x257F00B000257F00C000209F00B000209F000001F0001A3F00D0010001BFF00C001000502F00100055FF000515F000108F00059CF0005CAF440000),
  (6, 6, 0x7E51301F0E03, 66, 0x257F00200023EF00A0020001A3F000223F00D00100C00100D001000502F001000555F000108F000556F00059CF0005CAF400000),
  (6, 6, 0x8551301F0E03, 66, 0x4EAF00200023EF00A0020004EEF0001A1F0001A5F0010004F9F00100D001000502F001000539F00053AF00055FF00059CF0005CAF400000),
  (7, 6, 0x7351301F0E03, 96, 0x4E3F0257F0257F02C2004E4F04E5F04E6F02B2004E9F04EAF023EF0A0209FA020001F2004ECF04EEF01A3F004F3F04F5F01A1F004F7F04F8F01A5F0C04F9FC00257F110BDD00002F11004FEF0500F0502F00209F1100515F0517F051CF00535F0539F0108F0054EF0556F055FF0058EF0593F059CF005BBF05C2F05CAF40619F00624F00637F00641F00650F005FBF),
  (4, 4, 0x7E512A18, 37, 0x257F00200A00100C00100900200018AF0080014000),
  (5, 5, 0x7351302A18, 56, 0x257F0020004E3F00200023EF00A00100C00100D00100900200018AF00B00800140000),
  (5, 5, 0x7E511F180F, 56, 0x257F00200A0020001A3F00900200018AF000209F00D00100C0010004E4F00100800140000),
  (6, 6, 0x7351301F180F, 75, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F00900200018AF00B000209F0001A5F00C00100D0010004E4F001008001400000),
  (5, 5, 0x7E5123180E, 59, 0x257F00200A0020001A3F00900200018AF006000209F00D00100C0010004E6F00100800140000),
  (6, 6, 0x73513023180E, 78, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F00900200018AF00B006000209F0001A5F00C00100D0010004E6F001008001400000),
  (4, 4, 0x7F512918, 37, 0x257F00200A00100C00100900200018AF0080014000),
  (5, 5, 0x7351342918, 59, 0x257F0020004E3F00200023EF00A00100C00100D00100900200018AF00600B00800140000),
  (5, 5, 0x7F511F180E, 56, 0x257F00200A0020001A3F00900200018AF000209F00D00100C0010004E4F00100800140000),
  (6, 6, 0x7351341F180E, 78, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F00900200018AF00600B000209F0001A5F00C00100D0010004E4F001008001400000),
  (4, 4, 0x7E552918, 40, 0x257F00200A00100C00100900200600C0080014000),
  (5, 5, 0x7355302918, 59, 0x257F0020004E3F00200023EF00A00100C00100D00100900200600C00B00800140000),
  (5, 5, 0x7E551F180E, 59, 0x257F00200A0020001A3F00900200600C000209F00D00100C0010004E4F00100800140000),
  (6, 6, 0x7355301F180E, 78, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F00900200600C00B000209F0001A5F00C00100D0010004E4F001008001400000),
  (5, 5, 0x7451302918, 56, 0x257F0020004EAF00200023EF00A00100C00100D00100900200018AF00B00800140000),
  (6, 6, 0x7451301F180E, 75, 0x257F0020004E9F00200023EF00A0020001A3F0001A1F00900200018AF00B000209F0001A5F00C00100D0010004E3F001008001400000),
  (5, 5, 0x7E51291803, 47, 0x257F00200A00100C00100900200018AF0080010004ECF0004E8F0004F2F40000),
  (6, 6, 0x735130291803, 69, 0x257F0020004E3F00200023EF00A00100C00100D00100900200018AF00B0080010004E5F0004E8F0004ECF0004F2F400000),
  (6, 6, 0x7E511F180E03, 69, 0x257F00200A0020001A3F00900200018AF000209F00D00100C0010004E4F0010080010004ECF0004E8F0004F0F0004F2F400000),
  (7, 7, 0x7351301F180E03, 91, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F00900200018AF00B000209F0001A5F00C00100D0010004E4F0010080010004E6F0004E8F0004ECF0004F0F0004F2F4000000),
  (4, 4, 0x7E512A09, 40, 0x257F00200A00100C001000139F002000126F00C00E0014000),
  (5, 5, 0x7351302A09, 59, 0x257F0020004E3F00200023EF00A00100C00100D001000128F000126F00C000139F00B00E00140000),
  (5, 5, 0x7E511F0F09, 62, 0x257F00200A0020001A3F00D00100C0010004E4F001000139F002000144F00C00E000209F000107F00140000),
  (6, 6, 0x7351301F0F09, 81, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F0001A5F00C00100D0010004E4F001000128F00010DF00C000139F00B00E000209F000107F001400000),
  (5, 5, 0x735730230E, 59, 0x128F002000144F002000139F00B00A00200E000209F0001A1F0001A5F00013DF00100D001000126F00140000),
  (5, 5, 0x7E51230E09, 59, 0x257F00200A0020001A3F00D00100C0010004E7F001000139F002000144F00C00E000209F00013DF40000),
  (6, 6, 0x735130230E09, 78, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F0001A5F00C00100D0010004E7F001000128F0004E4F00C000139F00B00E000209F00013DF400000),
  (5, 5, 0x7357341F0E, 59, 0x128F002000144F002000139F00B00A00200E000209F0001A1F0001A5F00013DF00100D001000126F00140000),
  (4, 4, 0x7F512909, 40, 0x257F00200A00100C001000139F002000126F00C00E0014000),
  (5, 5, 0x7351342909, 59, 0x257F0020004E3F00200023EF00A00100C00100D001000128F000126F00C000139F00B00E00140000),
  (5, 5, 0x7F511F0E09, 59, 0x257F00200A0020001A3F00D00100C0010004E4F001000139F002000144F00C00E000209F00013DF40000),
  (6, 6, 0x7351341F0E09, 78, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F0001A5F00C00100D0010004E4F001000128F0004E6F00C000139F00B00E000209F00013DF400000),
  (5, 5, 0x7451302909, 62, 0x257F0020004E6F00200023EF00A00100C00100D001000107F002000126F00C000139F00B00E00140000),
  (6, 6, 0x7451301F0E09, 81, 0x257F0020004E5F00200023EF00A0020001A3F0001A1F0001A5F00C00100D0010004E3F001000107F002000112F00C000139F00B00E000209F00013DF400000),
  (6, 6, 0x7357301F0E03, 72, 0x128F002000144F002000139F00B00A00200E000209F0001A1F0001A5F00013DF00100D001000126F001000112F0004E9F0004ECF00010DF400000),
  (5, 5, 0x7E51290903, 50, 0x257F00200A00100C001000139F002000126F00C00E0010004E9F000108F0004F1F40000),
  (6, 6, 0x735130290903, 72, 0x257F0020004E3F00200023EF00A00100C00100D001000128F000126F00C000139F00B00E0010004E6F000108F0004E9F0004F1F400000),
  (6, 6, 0x7E511F0E0903, 72, 0x257F00200A0020001A3F00D00100C0010004E4F001000139F002000144F00C00E000209F00013DF0004E9F000108F0004EEF0004F1F400000),
  (7, 7, 0x7351301F0E0903, 94, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F0001A5F00C00100D0010004E4F001000128F0004E6F00C000139F00B00E000209F00013DF0004E7F000108F0004E9F0004EEF0004F1F4000000),
  (5, 5, 0x7E51292718, 62, 0x257F00200A00100C00100A0020001A3F00600E00100900200018AF00800100600052EF40000),
  (6, 6, 0x735130292718, 87, 0x257F0020004E3F00200023EF00A00100C00100D00100A0020001A3F006000139F00600E00100900200018AF00B00800100600052BF400000),
  (5, 5, 0x735E302D0E, 59, 0xA002000144F002000139F00600900200600C00B0001A5F00013DF00100D00100800140000),
  (5, 5, 0x7E512D270E, 62, 0x257F00200900200018AF00A002000144F0060060005CBF00D00100C00100800100013DF00140000),
  (6, 6, 0x7351302D270E, 84, 0x257F0020004E3F00200023EF00900200018AF00B00A0020004E4F006000139F0060060005C8F0001A5F00C00100D00100800100013DF001400000),
  (5, 5, 0x735E3D180E, 59, 0xA00200A00200E00600900200600C00B0001A5F00013DF00100D00100800140000),
  (6, 6, 0x73513D27180E, 84, 0x257F00200A00200023EF00A0020004E3F00600E00600900200018AF00B0060001A1F0001A5F00C00100D00100013DF001008001400000),
  (6, 6, 0x735E301F180E, 78, 0xA002000144F002000139F00600A0020004E4F00900200600C00B0004E7F0001A5F00013DF00100D0010001A3F001008001400000),
  (6, 6, 0x7E51271F180E, 81, 0x257F00200A002000144F00600A002000121F00900200018AF006000516F0004E7F00D00100C00100013DF0010004EAF001008001400000),
  (7, 7, 0x735130271F180E, 106, 0x257F0020004E3F00200023EF00A0020004E4F006000139F00600A002000121F0004E5F00900200018AF00B006000513F0004E7F0001A5F00C00100D00100013DF0010004EAF0010080014000000),
  (5, 5, 0x73513B3829, 62, 0x257F00200900200018AF000128F002000126F0060060005AEF00A00100C00100800100D00140000),
  (5, 5, 0x7E51382918, 62, 0x257F002000139F00200023EF00600A00100C00100D00100900200018AF006000539F00800140000),
  (6, 6, 0x735138302918, 81, 0x257F002000128F002000126F0060004E3F00200013AF00A00100C00100D00100D00100900200018AF006000536F0004E4F008001400000),
  (5, 5, 0x73633B1F0E, 59, 0x128F00200900200600C00A00200E006000209F0001A5F00D001008001000126F00140000),
  (6, 6, 0x73513B381F0E, 84, 0x257F00200900200018AF000128F0020004E3F006006000595F00A0020001A3F000209F00E0060001A5F00C00100800100D0010004E6F001400000),
  (5, 5, 0x73633D180E, 59, 0x128F00200A00200E00600900200600C000209F0001A5F00D00100D00100800140000),
  (6, 6, 0x73513D38180E, 84, 0x257F00200A0020001A3F000128F0020004E3F00600E00600900200018AF000209F0060001A1F0001A5F00C00100D00100D001008001400000),
  (6, 6, 0x7E51381F180E, 87, 0x257F002000139F00200023EF00600A0020001A3F00E00600900200018AF00600051FF000209F00D00100C00100D0010004E8F001008001400000),
  (6, 6, 0x7363301F180E, 78, 0x128F00200023EF00200A00200E0060004E5F00900200600C0004E7F000209F0001A5F00D00100D001000126F001008001400000),
  (7, 7, 0x735138301F180E, 106, 0x257F002000128F0020004E3F0060004E4F00200013AF00A0020001A3F00E0060004E5F00900200018AF00600051DF0004E7F000209F0001A5F00C00100D00100D0010004E9F0010080014000000),
  (6, 6, 0x734F301F180E, 84, 0x2006000144F0020001BBF00600A002000224F0060001A1F009002006000107F00B000209F0001A5F00100600D001000126F001008001400000),
  (5, 5, 0x735730291E, 65, 0x128F002000144F002000139F00600A00200E00800B008009002006000257F00B000002F008000209F40000),
  (5, 5, 0x8A57301F1E, 62, 0x128F00200B002000139F00600A00200E0060001A1F008002006000257F00B000002F000209F000209F30000),
  (6, 6, 0x7357301F1E0E, 84, 0x128F002000144F002000139F00600A00200E0060001A1F009002006000257F00B000002F000209F000209F0004E3F00C00800B0080004E4F008400000),
  (5, 5, 0x7357302D29, 62, 0x128F002000144F002000139F00600900200600C00B00A00100013DF00100D00100800140000),
  (6, 6, 0x735730291F18, 81, 0x128F002000144F002000139F00600A00100013DF00100D00100A0020001A3F0060001A1F00900200600C00B0080010004E3F400000),
  (6, 6, 0x73573029180E, 84, 0x128F002000144F002000139F00600A00200E0060001BBF00E00900200600C00B000209F000209F0001A5F00C0060001BBF000139F0004E7F000107F400000),
  (5, 5, 0x875A301F18, 56, 0x128F001000139F00200D00100A00200E0010001A1F00900200800100B000209F40000),
  (6, 6, 0x735A57301F18, 81, 0x1A5F0010004E3F002000144F00200D001000139F0001BBF00A00200E00100E000224F0001A1F009002008001000107F00013DF00B000209F400000),
  (5, 5, 0x8A7C57301F, 62, 0x800100013DF00100600C00D00100B00B000139F006000209F001000209F000001F00E0060001A1F047AF4000),
  (6, 6, 0x8A7357301F18, 81, 0x13DF001000257F00600D0010001BFF000139F000139F006000224F001000224F00E00E0060001A1F0080010004E3F000107F00600C00B000209F740000),
  (6, 6, 0x8A57301F180E, 81, 0x128F0020001BBF002000139F00600A00200E0060001A1F00900200600C00B000209F00C0060001BBF000139F0001A5F00E0004EBF000107F700000),
  (5, 5, 0x73573D2D0E, 62, 0x128F00200A002000139F00600900200600C00B00B0001A5F00013DF00100D00100800140000),
  (6, 6, 0x7357302D1F0E, 81, 0x128F002000144F002000139F00600900200600C00B00A002000501F0060004E3F0001A5F00013DF00100D0010080010004EBF001400000),
  (5, 5, 0x73573B2D0E, 62, 0x128F002009002006000209F00900200600B00B00E0001A5F00013DF00100800100800140000),
  (6, 6, 0x7357302D180E, 81, 0x128F002000144F002000139F006009002006000224F0001A1F009002006000209F0004E3F0001A5F00013DF00100D001008001008001400000),
  (5, 5, 0x73573D3B0E, 62, 0x128F00200A00200E00600900200600C00B000209F0001A5F00013DF00100D00100800140000),
  (5, 5, 0x7E573B1F0E, 62, 0x128F00200900200600C00A00200E006000209F00D00100013DF001008001000126F00140000),
  (6, 6, 0x73573B301F0E, 81, 0x128F00200900200600C0004E3F0020004FBF00600A00200E006000209F0004E4F0001A5F00013DF00100800100D001000126F001400000),
  (6, 6, 0x73573B1F180E, 81, 0x128F0020090020060001BBF00A00200E0060001A1F00900200600B0004E7F0001A5F00013DF001008001000126F001008001400000),
  (5, 5, 0x7E7C571F0E, 65, 0x900B000139F00900600C000209F009000209F000001F00E00600D00100800100013DF001000126F00144000),
  (6, 6, 0x7C7357301F0E, 84, 0x600C000257F00900B00B0004E3F009000139F006000209F000001F000209F00900E0060001A1F0080010004EEF00013DF00100D001000126F001440000),
  (6, 6, 0x73573D30180E, 81, 0x128F00200A00200E006000223F0020004FDF00600900200600C000209F0004E8F0001A5F00013DF00100D00100D001008001400000),
  (6, 6, 0x73573D1F180E, 81, 0x128F00200A002000139F00600A002000508F00600900200600C00B0004EDF0001A5F00013DF00100D0010001A1F001008001400000),
  (6, 6, 0x7E73571F180E, 84, 0x139F006000257F006000224F00E000224F00E00E00600B00B0004E6F000107F00600C000209F00D0010001BFF00013DF001000126F001008001440000),
  (6, 6, 0x7E57301F180E, 81, 0x128F00200023EF00600A00200E006000223F00900200600C0004EAF000209F00D00100013DF00100D001000126F001008001400000),
  (6, 6, 0x8757301F180E, 81, 0x139F002000139F0001BBF00A00200E000224F0001A1F009002000107F000128F00B000209F0001A5F0010004F5F00100D001000126F001008001400000),
  (7, 6, 0x7357301F180E, 116, 0x4E3F0257F0128F0262004E4F04E5F0144F020139F2004FFF0139F0139F0601BBF60A0224FA02E20050AFEE060224F6004E6F04E7F01A1F0904E8F9020107F2060107F60C0516FC004EAF04EBFB004EEF04F0F0209F004F2F04F3F01A5F0C04F5F013DF0611001BBFDD00139F11004F7F04F8F0126F0E11004FAF8800107F114066FF004FDF0068DF00697F006A3F006A6F),
  (5, 5, 0x7E57512918, 56, 0x139F00200013AF00200A00100E001000121F00100900200600055EF000108F00800140000),
  (5, 5, 0x8557302918, 62, 0x128F00200013AF002000139F00600A00100E00100D001009002006000257F00B00800140000),
  (6, 6, 0x735751302918, 81, 0x128F0020004E3F0020004E4F002000139F00600013AF00A00100E001000121F00100D00100900200600055CF000108F00B008001400000),
  (5, 5, 0x7E58571F18, 62, 0xD001000139F00200013DF00100A002000121F00100E00600900200800100600C000209F40000),
  (6, 6, 0x735857301F18, 87, 0x1A5F001000128F00200013DF0010004E3F00200D001000139F00600A002000121F00100E0060001A1F00900200800100600C00B000209F400000),
  (6, 6, 0x7E57511F180E, 81, 0x139F00200013AF00200A00200E006000121F009002006000543F000108F000209F00D00100013DF0010004E4F0010004E7F001008001400000),
  (6, 6, 0x8557301F180E, 87, 0x128F00200013AF002000139F00600A00200E0060001A1F009002006000257F00B000209F0001A5F00100013DF00100D0010004E7F001008001400000),
  (7, 7, 0x735751301F180E, 106, 0x128F0020004E3F0020004E4F002000139F00600013AF00A00200E006000121F0001A1F009002006000541F000108F00B000209F0001A5F00013DF0010004E5F00100D0010004E7F0010080014000000),
  (5, 5, 0x7957302918, 62, 0x128F002000139F002000139F0001BBF00A00100E00100D001009002000107F000128F00B00800140000),
  (6, 6, 0x7957301F180E, 84, 0x128F002000139F002000139F0001BBF00A00200E000224F0001A1F009002000107F000128F00B000209F0001A5F00C00100D0010004E3F001008001400000),
  (5, 5, 0x7E57291809, 59, 0x139F00200A00100E001009002000107F00C008001000139F00200E001000107F000126F40000),
  (6, 6, 0x735730291809, 84, 0x257F0020004E3F002000139F0001BBF00A00100E00100D001009002000107F00C00B0080010004E5F000139F0001BBF00E001000107F000126F400000),
  (6, 6, 0x7E571F180E09, 84, 0x139F00200A00200E000224F009002000107F00C000209F00D00100C0010004E4F001008001000139F00200E000224F000107F000144F000667F400000),
  (7, 7, 0x7357301F180E09, 109, 0x257F0020004E3F002000139F0001BBF00A00200E000224F0001A1F009002000107F00C00B000209F0001A5F00C00100D0010004E4F0010080010004E6F000139F0001BBF00E000224F000107F000524F000667F4000000),
  (5, 5, 0x7C79513029, 62, 0x9000592F000257F000107F000257F00900B00B000139F00900023EF008001000209F00100C00100D00144000),
  (4, 4, 0x73513A29, 37, 0x257F0020005E7F00200020CF00A00100C00100D0014000),
  (4, 4, 0x7E512916, 34, 0x257F00200A00100C0010005E8F00200020CF000209F4000),
  (5, 5, 0x7351302916, 53, 0x257F0020004E3F00200023EF00A00100C00100D001000595F00200020CF0004E4F000209F40000),
  (5, 5, 0x7E79512918, 62, 0x139F006000257F000139F000257F00600D00100E00100C00100B00B0060004E4F00018AF00800144000),
  (6, 6, 0x797351302918, 81, 0x257F006000257F000128F000139F0060004E3F000139F00023EF00E001000224F00100C00100D0010060004E4F0004E7F000107F00018AF00B008001440000),
  (6, 6, 0x8A7951301F18, 78, 0x128F00100C001000257F00600D001000139F00600023EF000224F00100E0060001A3F0001A1F0080010060001A5F00018AF00B000209F740000),
  (6, 6, 0x7C7951301F0E, 84, 0x9000589F000257F000107F000257F00900B00B000139F00900023EF000209F000001F000209F0090001A3F0001A1F00800100013DF00C00100D0010004E9F001440000),
  (5, 5, 0x7351301F1D, 56, 0x257F0020001BDF00200023EF00A0020001A3F0001A1F0001A5F00100C00100D001000209F00140000),
  (5, 5, 0x73513A1F0E, 53, 0x257F0020005D2F00200020CF00A0020001A3F000209F0001A5F00C00100D0010004EAF00140000),
  (5, 5, 0x7E511F160E, 53, 0x257F00200A0020001A3F0005D3F00200020CF000209F00D00100C0010004EAF0010001BDF40000),
  (6, 6, 0x7351301F160E, 72, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F00058DF00200020CF0004E4F000209F0001A5F00C00100D0010004EAF0010004E5F400000),
  (6, 6, 0x7E79511F180E, 84, 0x139F006000257F000139F000257F006000224F00E00E0060001A3F00B00B0060004E4F00018AF000209F00D00100013DF00C0010004EAF001008001440000),
  (7, 7, 0x797351301F180E, 103, 0x257F006000257F000128F000139F0060004E3F000139F00023EF00E006000224F00E0001A3F0001A1F0060004E4F0004E8F000107F00018AF00B000209F00013DF0004E9F00C00100D0010004EAF0010080014400000),
  (6, 6, 0x795130291809, 81, 0x257F002000139F00200023EF00A00100C00100D00100900200018AF00B0080010004F6F000128F000139F0001BBF00E001000107F000128F400000),
  (7, 7, 0x7951301F180E09, 103, 0x257F002000139F00200023EF00A0020001A3F0001A1F00900200018AF00B000209F0001A5F00C00100D0010004E3F0010080010004F6F000128F000139F0001BBF00E000224F000107F000128F000676F4000000),
  (5, 5, 0x7E51291E09, 65, 0x257F00200A00200C00800900200C000107F008000209F000139F002000144F00600E00800600057CF40000),
  (6, 6, 0x735130291E09, 90, 0x257F0020004E3F00200023EF00A00200C00800B00800900200C000107F00B000002F008000209F000128F00051CF006000139F00600E008006000579F400000),
  (6, 6, 0x8A51301F1E09, 84, 0xC00200B00200023EF00A0020001A3F0001A1F00800200C000107F00B000002F000209F000209F000128F00051CF006000139F00600E0060060001A5F300000),
  (6, 6, 0x7E511F1E0E09, 84, 0x257F00200A0020001A3F00900200C000107F000209F000209F00B00200C0080004E5F008000139F002000144F00600E00600600055FF00068AF400000),
  (7, 7, 0x7351301F1E0E09, 109, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F00900200C000107F00B000002F000209F000209F0004E4F00C00800B0080004E5F008000128F00051DF006000139F00600E00600600055CF00068AF4000000),
  (5, 5, 0x7E6C511809, 62, 0x2001000257F002000257F00100900200800100018AF000139F002006001000126F00600600058FF70000),
  (6, 6, 0x736C51301809, 84, 0x2001000257F002000257F0010004E3F00200D00100023EF00900200800100018AF00B000128F006001000126F006000139F00600600058FF700000),
  (4, 4, 0x7E512F2C, 40, 0x257F00200900200C00E00A00200C008008000692F4000),
  (5, 5, 0x7351302F2C, 62, 0x257F0020004E3F00200023EF00900200C00E00B000002F00A00200C00800B008008000692F40000),
  (5, 5, 0x7E512C2918, 56, 0x257F00200A00200C00600A00200C00E00900200018AF00600068EF0004E4F00E40000),
  (6, 6, 0x7351302C2918, 81, 0x257F0020004E3F00200023EF00A00200C006000139F00600A00200C00E0001BBF00E00900200018AF00B00600068EF0004E4F00E400000),
  (4, 4, 0x7E512904, 34, 0x257F00200A00100C001000128F000108F000696F0014000),
  (5, 5, 0x7351302904, 53, 0x257F0020004E3F00200023EF00A00100C00100D001000128F000108F000124F000696F00140000),
  (5, 5, 0x7E512F2909, 59, 0x257F00200900200C000107F00A00200C008000139F002000126F0060060004E4F0004E8F00840000),
  (6, 6, 0x7351302F2909, 84, 0x257F0020004E3F00200023EF00900200C000107F00B000002F00A00200C00800B008000128F000126F006000139F0060060004E4F0004E8F008400000),
  (4, 4, 0x75513029, 37, 0x257F002000605F00200023EF00A00100C00100D0014000),
  (4, 4, 0x7E512905, 34, 0x257F00200A00100C001000606F002000108F00013DF4000),
  (5, 5, 0x7351302905, 53, 0x257F0020004E3F00200023EF00A00100C00100D0010004E4F000108F000603F00600013DF40000),
  (5, 5, 0x73613B2909, 62, 0x257F00200900200B000107F00A00100D001008001000128F000126F00600600023EF00E00140000),
  (5, 5, 0x7E513B2909, 62, 0x257F00200900200018AF00A00100C001008001000128F002000126F0060060004E5F00E00140000),
  (6, 6, 0x73513B302909, 81, 0x257F00200900200018AF0004E3F0020004E4F00A00100C00100800100D001000128F000126F0060060004E5F00053AF00600E001400000),
  (5, 5, 0x735B3B2909, 62, 0x900200900200B000139F00A001008001008001000128F00600B0060001BBF00E00140000),
  (6, 6, 0x73513B291809, 81, 0x257F00200900200023EF00A00100C0010080010090020004E3F008001000128F000126F0060060001BBF00E00100600B400000),
  (3, 3, 0x7E512B, 21, 0x257F00200A00100C001400),
  (4, 4, 0x7351302B, 37, 0x257F0020004E3F00200023EF00A00100C00100D0014000),
  (3, 3, 0x805129, 21, 0x257F00200A00100C001400),
  (4, 4, 0x73513629, 40, 0x257F0020004E3F00200023EF00600A00100C00100D0014000),
  (4, 4, 0x77513029, 37, 0x257F0020004E4F00200023EF00A00100C00100D0014000),
  (4, 4, 0x7E512907, 34, 0x257F00200A00100C0010004E5F000108F0060004E7F4000),
  (5, 5, 0x7351302907, 53, 0x257F0020004E3F00200023EF00A00100C00100D0010004E4F000108F0060004E5F0004E7F40000),
  (5, 5, 0x73615B2909, 62, 0x20CF00200900200B00B00A00100D001008001000128F000139F00600600023EF00E00140000),
  (5, 5, 0x7E5B512909, 59, 0x900200020CF00200A00100800100018AF001000139F0020060004E5F000108F00600E00140000),
  (6, 6, 0x735B51302909, 81, 0x900200020CF0020004E3F00200B0004E4F00A00100800100018AF00100D001000128F0060004E5F000108F006000139F00600E001400000),
  (5, 5, 0x7E5B291809, 59, 0x900200A001008001009002008001000139F00200600C00E00100600018AF40000),
  (6, 6, 0x735B30291809, 81, 0x90020004E3F00200023EF00A00100800100D0010090020004EFF008001000128F00600C000139F00600E00100600018AF400000),
  (5, 5, 0x7E7C512909, 65, 0x900B000257F009000257F000107F00D00100800100C001000139F00900600059FF000126F00600E00144000),
  (6, 6, 0x7C7351302909, 84, 0x257F000107F000257F00900B00B0004E3F00900023EF008001000209F00100C00100D00100600059CF000516F000126F006000139F00600E001440000),
  (4, 4, 0x885F1809, 40, 0xA001009002008001000139F00200E0010060005ABF4000),
  (5, 5, 0x73615F1809, 59, 0x4E3F00200A00100D00100900200B008001000128F000139F00600E0010060005ABF40000),
  (5, 5, 0x7E5F511809, 56, 0xA0010004E4F00200900200800100018AF000139F00200E001000121F0060060005ABF40000),
  (5, 5, 0x855F301809, 62, 0xA0010004E5F00200D00100900200800100B000128F00200E001000139F0060060005ABF40000),
  (6, 6, 0x735F51301809, 78, 0xA0010004E3F0020004E4F00200D0010004E5F00900200800100018AF00B000128F00E001000121F006000139F0060060005ABF400000),
  (5, 5, 0x8851291809, 56, 0xA0010004E7F00100900200020CF008001000139F00200013AF00600E0010060005ABF40000),
  (6, 6, 0x736151291809, 81, 0x4E3F00200023EF00200A00100D0010004E7F00100900200B0004EFF008001000128F000139F00600013AF00600E0010060005ABF400000),
  (6, 6, 0x736130291809, 81, 0x257F00200023EF00200A00100D00100D00100900200018AF0004FCF008001000128F000126F00600013AF00600E0010060005ABF400000),
  (5, 5, 0x5129180D09, 62, 0x44C44144018AF44844144C402401442449402440126F44644E4414464405ABF44604247404),
  (4, 4, 0x82815129, 40, 0x9000624F000257F000139F000257F00900800100D00100C0014400),
  (5, 5, 0x817E512918, 56, 0x257F006000257F000139F00D00100D00100C00100600051FF0004E3F000139F00018AF00800144000),
  (5, 5, 0x827E512909, 59, 0x257F000107F000257F00900800100D00100C001006000502F0004E4F009000126F00600E00144000),
  (6, 5, 0x7E51291809, 86, 0x4E9F0257F0257F02C20ADA02110C04ECFC00257F110904E3F9020107F2004F2F04F4F018AF080506F8010107F100139F04E4F0139F026200527F0531F0126F0C660E050AFE016100107F6600565F0578F05ADF404E6F006CAF0050EF006F2F00701F),
  (6, 6, 0x7E7351291809, 84, 0x257F000139F000257F00C00D001000224F00100C00100B00B0004F1F000107F00018AF008001000139F006000520F000126F00600E0010060005ADF440000),
  (6, 6, 0x7E5130291809, 81, 0x257F00200023EF00A00100C00100D00100900200018AF000502F008001000128F002000126F006000558F00600E0010060005ADF400000),
  (6, 6, 0x855130291809, 81, 0x4ECF00200023EF00A0010004EEF00100D00100900200020CF00B008001000128F002000533F006000139F00600E0010060005ADF400000),
  (7, 6, 0x735130291809, 116, 0x4E3F0257F0257F02C2004E4F04E5F04E6F020139F2004EBF04ECF023EF0A0224FA02110C04EEFC00257F11001BBFDD00139F110904F3F9020107F2004F5F04F7F018AF00501F0503FB080509F8010107F100519F0522F0128F0052AF0533F0126F0C6600139F0559F0139F001BBF660E050DFE016100107F6600568F057BF05ADF406C2F006CDF006E0F00511F006F5F00704F),
  (5, 5, 0x7E512D2909, 62, 0x257F00200900200018AF00A00100C001008001000139F002000144F00600600050DF00013DF00140000),
  (6, 6, 0x7351302D2909, 84, 0x257F0020004E3F00200023EF00900200018AF00B00A00100C00100D001008001000128F00054FF006000139F00600600050DF00013DF001400000),
  (6, 6, 0x7E51291F1809, 81, 0x257F00200A00100C00100A0020001A3F00900200018AF0080010004E4F000139F002000144F00600013DF001000568F0060060005AFF400000),
  (7, 7, 0x735130291F1809, 106, 0x257F0020004E3F00200023EF00A00100C00100D00100A0020001A3F0001A1F00900200018AF00B0080010004E4F000128F000550F006000139F00600013DF001000568F0060060005AFF4000000),
  (6, 6, 0x7E5129180E09, 84, 0x257F00200A00200C00E00900200018AF000209F000209F0001BBF00200C000257F00051CF000107F000139F002000144F00600E0060060005AFF0006BDF400000),
  (7, 7, 0x73513029180E09, 109, 0x257F0020004E3F00200023EF00A00200C00E0001BBF00E00900200018AF00B000209F000209F0001A5F00C000257F0001BBF000139F00051CF000107F000128F000551F006000139F00600E0060060005AFF0006BDF4000000),
  (5, 5, 0x88581F1809, 62, 0xD00100A0020004F9F001009002008001000209F000139F00200013DF00100E0060060005AFF40000),
  (6, 6, 0x7361581F1809, 84, 0x4E3F00200023EF00100D00100A0020001A1F0004F9F00100900200B008001000209F000128F000139F00600013DF00100E0060060005AFF400000),
  (6, 6, 0x7E58511F1809, 81, 0xD0010004E4F00200A0020004F9F0010001A3F00900200800100018AF000209F000139F00200013DF00100053BF00600E0060060005AFF400000),
  (6, 6, 0x8558301F1809, 87, 0xC0010004E5F00200D00100A0020004F9F0010001A1F00900200800100B000209F000128F00200013DF001000139F00600E0060060005AFF400000),
  (7, 7, 0x735851301F1809, 106, 0x1A5F0010004E3F0020004E4F00200D0010004E5F00A0020004F9F0010001A3F0001A1F00900200800100018AF00B000209F000128F00013DF00100053CF006000139F00600E0060060005AFF4000000),
  (6, 6, 0x8A7C51301F09, 84, 0x800100C001000257F000107F00D00100B00B00023EF000209F001000209F000001F0001A3F0001A1F00013DF0060001A5F000554F006000139F00600E006047AF40000),
  (7, 7, 0x8A7351301F1809, 103, 0xC001000257F00C00D0010001BFF000139F00023EF000224F001000224F00E0001A3F0001A1F0080010004E3F000107F00018AF00B000209F00013DF00052EF000554F006000139F00600E0060060005B0F7400000),
  (7, 7, 0x8A51301F180E09, 103, 0xC0020001BBF00200023EF00A0020001A3F0001A1F00900200018AF00B000209F00C000257F0001BBF000139F0001A5F00E000523F000107F000128F000554F006000139F00600E0060060005B0F0006C4F7000000),
  (4, 4, 0x7E511F10, 37, 0x257F00200A0020001A3F00D00100C0010006CFF0014000),
  (5, 5, 0x7351301F10, 53, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F000128F00C00100D0010006CFF00140000),
  (5, 5, 0x7351351F0E, 56, 0x257F002000128F00200023EF00A0020001A3F0001A1F0060001A5F00C00100D001000124F00140000),
  (5, 5, 0x7E511F0E04, 53, 0x257F00200A0020001A3F00D00100C00100051EF001000128F000108F00065DF0060004E5F40000),
  (6, 6, 0x7351301F0E04, 72, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F0001A5F00C00100D00100051EF001000128F000108F0004E4F00065AF0060004E5F400000),
  (6, 6, 0x73513D2D0E09, 81, 0x257F00200A00200023EF00900200018AF00B00B0001A5F00C00100D001008001000128F000559F006000139F0060060001A1F00013DF400000),
  (5, 5, 0x7E5C2D0E09, 62, 0xA002009002000209F000107F00D00100C001008001000139F002000144F0060060001A3F00013DF40000),
  (6, 6, 0x735C302D0E09, 81, 0xA0020004E3F00200023EF009002000209F000107F00B0001A5F00C00100D001008001000128F000579F006000139F0060060001A3F00013DF400000),
  (6, 6, 0x7E512D1F0E09, 81, 0x257F00200900200018AF00A0020004E4F00D00100C0010080010004F8F001000139F002000144F0060060004E7F000579F00600013DF400000),
  (7, 7, 0x7351302D1F0E09, 103, 0x257F0020004E3F00200023EF00900200018AF00B00A0020004E4F0004E6F0001A5F00C00100D0010080010004F8F001000128F00055CF006000139F0060060004E7F000579F00600013DF4000000),
  (6, 6, 0x73513B2D0E09, 81, 0x257F00200900200023EF0090020001A3F00B00E0001A5F00C001008001008001000128F00055CF006006000209F00600B00013DF400000),
  (5, 5, 0x7E5B2D0E09, 62, 0x9002009002000209F00E00D001008001008001000139F002006000209F006000224F00013DF40000),
  (6, 6, 0x735B302D0E09, 81, 0x90020004E3F00200023EF009002000209F00E0001A1F0001A5F00800100D001008001000128F006000209F000139F006006000224F00013DF400000),
  (6, 6, 0x7E512D180E09, 81, 0x257F0020090020001A3F0090020004E4F00D00100C001008001008001000139F002000144F006006000224F006000209F00013DF400000),
  (7, 7, 0x7351302D180E09, 103, 0x257F0020004E3F00200023EF0090020001A3F0001A1F0090020004E4F0004E6F0001A5F00C00100D001008001008001000128F00055FF006000139F006006000224F006000209F00013DF4000000),
  (5, 5, 0x735130240E, 56, 0x257F002000141F00200023EF00A0020001A3F0001A1F0060001A5F00C00100D00100013DF00140000),
  (5, 5, 0x7551301F0E, 53, 0x257F00200062DF00200023EF00A0020001A3F0001A1F00013DF00C00100D001000527F00140000),
  (5, 5, 0x7E511F0E05, 53, 0x257F00200A0020001A3F00D00100C001000527F00100062EF002000108F000141F00013DF40000),
  (6, 6, 0x7351301F0E05, 72, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F0001A5F00C00100D001000527F0010004E4F000108F00062BF0060004E5F00013DF400000),
  (6, 6, 0x73513D3B0E09, 81, 0x257F00200A0020001A3F00900200018AF00B000209F0001A5F00C00100D001008001000128F000563F00600E0060060001A1F00013DF400000),
  (6, 6, 0x73613B1F0E09, 81, 0x257F00200900200B000107F00A0020001A3F000209F0001A5F00D001008001000528F001000128F00057BF00600600023EF00E00600013DF400000),
  (6, 6, 0x7E513B1F0E09, 84, 0x257F00200900200018AF00A0020001A3F000209F00D00100C001008001000528F001000128F002000564F0060060004E6F00E00600013DF400000),
  (7, 7, 0x73513B301F0E09, 103, 0x257F00200900200018AF0004E3F0020004E4F00A0020001A3F000209F0004E5F0001A5F00C00100800100D001000528F001000128F000564F0060060004E6F00057CF00600E00600013DF4000000),
  (6, 6, 0x735B3B1F0E09, 81, 0x900200900200B000139F00A0020001A3F0001A1F0001A5F008001008001000528F001000128F00600B0060001BBF00E00600013DF400000),
  (7, 7, 0x73513B1F180E09, 103, 0x257F00200900200023EF00A0020001A3F0001A1F0090020004E3F0004F0F0001A5F00C001008001000528F001008001000128F000565F0060060001BBF00E00600600B00013DF4000000),
  (4, 4, 0x7E511F12, 37, 0x257F00200A0020001A3F00D00100C001000528F0014000),
  (5, 5, 0x7351301F12, 53, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F0001A5F00C00100D001000528F00140000),
  (4, 4, 0x7E51250E, 40, 0x257F00200A0020001A3F00600D00100C00100052AF0014000),
  (5, 5, 0x735130250E, 56, 0x257F0020004E3F00200023EF00A0020001A3F0060001A1F0001A5F00C00100D00100052AF00140000),
  (4, 4, 0x80511F0E, 37, 0x257F00200A0020001A3F00D00100C00100052AF0014000),
  (5, 5, 0x7351361F0E, 56, 0x257F0020004E3F00200023EF00600A0020001A3F0001A1F0001A5F00C00100D00100052AF00140000),
  (5, 5, 0x7751301F0E, 53, 0x257F0020004E4F00200023EF00A0020001A3F0001A1F0001A5F00C00100D00100052AF00140000),
  (5, 5, 0x7E511F0E07, 53, 0x257F00200A0020001A3F00D00100C00100052AF0010004E5F000108F0060004E7F0004E9F40000),
  (6, 6, 0x7351301F0E07, 72, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F0001A5F00C00100D00100052AF0010004E4F000108F0060004E5F0004E7F0004E9F400000),
  (5, 5, 0x7E5C5B0E09, 62, 0xA002009002000209F000209F00D00100018AF001008001000139F00200E0060060001A3F00013DF40000),
  (6, 6, 0x735C5B300E09, 81, 0xA002009002000209F000209F0004E3F0020001A1F00B0001A5F00018AF00100800100D001000128F00E0060060001A3F000139F00600013DF400000),
  (6, 6, 0x73615B1F0E09, 81, 0x20CF00200900200B00B00A0020001A1F000209F0001A5F00D00100800100052CF001000128F000139F00600600023EF00E00600013DF400000),
  (6, 6, 0x7E5B511F0E09, 81, 0x900200020CF00200A002000209F0004E5F00D00100800100018AF00100052CF001000139F0020060004E7F000108F00600E00600013DF400000),
  (7, 7, 0x735B51301F0E09, 103, 0x900200020CF0020004E3F00200B0004E4F00A002000209F0004E5F0001A1F0001A5F00800100018AF00100D00100052CF001000128F0060004E7F000108F006000139F00600E00600013DF4000000),
  (6, 6, 0x7E5B1F180E09, 81, 0x900200A0020001A3F0090020004FEF00D00100800100052CF001008001000139F00200600C00E00600600018AF00013DF400000),
  (7, 7, 0x735B301F180E09, 103, 0x90020004E3F00200023EF00A0020001A3F0001A1F0090020004F3F0004FEF0001A5F00800100D00100052CF001008001000128F00600C000139F00600E00600600018AF00013DF4000000),
  (6, 6, 0x7E7C511F0E09, 90, 0x900B000257F009000257F000107F000209F009000209F000001F0001A3F00D00100800100C00100052CF001000139F0090060005C9F000575F00600E00600013DF440000),
  (7, 7, 0x7C7351301F0E09, 109, 0x257F000107F000257F00900B00B0004E3F00900023EF000209F000001F000209F0090001A3F0001A1F00800100050FF00C00100D00100052CF0010060005C6F000559F000575F006000139F00600E00600013DF4400000),
  (6, 6, 0x73613D180E09, 81, 0x257F00200A0020001A1F00E00900200018AF000209F0001A5F00D00100D001008001000128F000590F00600E0060060005DBF00013DF400000),
  (7, 7, 0x73513D30180E09, 103, 0x257F00200A0020001A3F000223F0020004E3F00900200018AF000209F0004FBF0001A5F00C00100D00100D001008001000128F000576F00600E006000590F0060060005DBF00013DF4000000),
  (6, 6, 0x735C3D180E09, 81, 0xA00200A0020001A1F000139F00900200018AF00B0001A5F00C00100D001008001000128F00059CF006000139F0060060005DBF00013DF400000),
  (7, 7, 0x73513D1F180E09, 103, 0x257F00200A00200023EF00A0020004E3F00900200018AF00B00050BF0001A5F00C00100D0010001A1F001008001000128F000577F006000139F00600059CF0060060005DBF00013DF4000000),
  (5, 5, 0x885C180E09, 59, 0xA002009002000209F00D001000530F001008001000139F00200E0060060005DBF00013DF40000),
  (6, 6, 0x73615C180E09, 81, 0x4E3F00200A0020001A1F00E00900200B000209F0001A5F00D001000530F001008001000128F000139F00600E0060060005DBF00013DF400000),
  (6, 6, 0x7E5C51180E09, 81, 0xA0020004E4F002009002000209F0004F1F00D001000530F0010001A3F001008001000139F00200E006000121F0060060005DBF00013DF400000),
  (6, 6, 0x855C30180E09, 84, 0xA0020004E5F0020001A1F009002000209F00B0001A3F001000530F00100D001008001000128F00200E006000139F0060060005DBF00013DF400000),
  (7, 7, 0x735C5130180E09, 103, 0xA0020004E3F0020004E4F0020001A1F0004E5F009002000209F0004F2F00B0001A5F000530F0010001A3F00100D001008001000128F00E006000121F006000139F0060060005DBF00013DF4000000),
  (6, 6, 0x7E5C1F180E09, 81, 0xA00200A00200900200018AF000510F00D00100C0010001A3F001008001000139F002000144F006000121F0060060005DBF00013DF400000),
  (7, 7, 0x735C301F180E09, 103, 0xA0020004E3F00200023EF00A0020004EAF00900200018AF00B000510F0001A5F00C00100D0010001A3F001008001000128F0005A2F006000139F006000121F0060060005DBF00013DF4000000),
  (6, 6, 0x88511F180E09, 78, 0xA0020004E9F00900200020CF000209F00D001000520F001000532F001008001000139F00200013AF00600E0060060005DBF00013DF400000),
  (7, 7, 0x7361511F180E09, 103, 0x4E3F00200023EF00200A0020001A1F0004E9F00900200B0004F5F000209F0001A5F00D001000520F001000532F001008001000128F000139F00600013AF00600E0060060005DBF00013DF4000000),
  (7, 7, 0x7361301F180E09, 103, 0x257F00200023EF00200A0020001A3F0004EFF00900200018AF000506F000209F0001A5F00D00100D001000532F001008001000128F00059AF00600013AF00600E0060060005DBF00013DF4000000),
  (6, 6, 0x511F180E0D09, 84, 0x4401A3F44018AF440209F44C441440532F44144844144C40240A442449402441402440144F44644E4464464405DBF44013DF446042444704),
  (5, 5, 0x8281511F0E, 62, 0x9000657F000257F000139F000257F009000209F000001F000209F0090001A3F00800100D00100C001000532F00144000),
  (6, 6, 0x817E511F180E, 81, 0x257F006000257F000139F00E006000224F00E0001A3F006000567F0004E3F000139F00018AF000209F00D00100D00100C001000532F001008001440000),
  (6, 6, 0x827E511F0E09, 84, 0x257F000107F000257F009000209F000001F000209F0090001A3F00800100D00100C001000532F00100600050DF0004E4F009000144F00600E00600013DF440000),
  (7, 6, 0x7E511F180E09, 116, 0x4E9F0257F0257F02C20A0224FA02E2004EBF04EEF01A3F0904E3F9020107F2004F8F04FAF018AF00512F0517F0209F001BBFDD02110C0525FC00257F1100529F052BF0532F0E1100560F8800107F1100139F04E4F0139F026200575F057CF0144F0C660E05A9FE00224F6600107F66005B3F05C6F05DDF006F7F06FCF013DF404E6F00718F00736F00740F00745F0074FF),
  (7, 7, 0x7E73511F180E09, 109, 0x257F000139F000257F00C000224F00E000224F00E0001A3F00B00B0004F7F000107F00018AF000209F00D0010001BFF00C001000532F001008001000139F006000568F000586F00600E0060060005DDF00013DF4400000),
  (7, 7, 0x7E51301F180E09, 106, 0x257F00200023EF00A0020001A3F000223F00900200018AF00050CF000209F00D00100C00100D001000532F001008001000128F002000586F0060005A2F00600E0060060005DDF00013DF4000000),
  (7, 7, 0x8551301F180E09, 106, 0x4ECF00200023EF00A0020004F0F0001A1F00900200020CF00B000209F0001A5F001000527F00100D001000532F001008001000128F00200057EF006000139F00600E0060060005DDF00013DF4000000),
  (8, 7, 0x7351301F180E09, 146, 0x4E3F0257F0257F02C2004E4F04E5F04E6F020139F2004EBF04ECF023EF0A0224FA02E2004EEF04F0F01A3F004F5F04F7F01A1F0904F9F9020107F2004FBF04FDF018AF0050BF050DFB00515F051AF0209F00524F0525F01A5F0C0527FC00257F11001BBFDD00139F110052CF052EF0532F0E1100563F8800107F1100568F056AF0128F00578F057EF0586F0C6600139F05A2F0139F001BBF660E05ACFE00224F6600107F66005B6F05C9F05DDF006FAF06FFF013DF40711F0071BF0072FF00739F00743F00748F00752F),
  (5, 5, 0x7E51291909, 65, 0x550257F5500DFF5500ABF5500DAF55C5500DAF50250255018AF500107F501541550139F5500DFF55006EF55655E5500DAF556050602F0331F5505),
  (6, 6, 0x735130291909, 90, 0x550257F5500DFF5504E3F5500DFF55023EF5500ABF5500DAF55C5500DAF5500C0F5500DAF50250255018AF500107F54B50B501541550128F55006EF556550139F55655E5500DAF5560505FFF0331F55505),
  (6, 6, 0x7E511F190E09, 90, 0x550257F5500DFF5500ABF5500DFF5501A3F50250255018AF500107F500209F540209F5500C0F5500DAF55C5500DAF5504E4F5500DAF451051550139F5500DFF55006EF55655E5565560505E4F55013DF0331F55055),
  (7, 7, 0x7351301F190E09, 115, 0x550257F5500DFF5504E3F5500DFF55023EF5500ABF5500DFF5501A3F5501A1F50250255018AF500107F54B50B500209F540209F5501A5F55C5500DAF5500C0F5500DAF5504E4F5500DAF451051550128F55006EF556550139F55655E5565560505E1F55013DF0331F555055),
  (5, 5, 0x7352301F0F, 59, 0x50250255004AF5500DFF450002F05B5500ABF5500DFF050001F450209F5501A1F5501A5F4510515500C0F5500DAF55002CF5500DAF0331F0555),
  (5, 5, 0x735230230E, 59, 0x50250255004AF5500DFF450002F05B5500ABF5500DFF0564565501A1F5501A5F4510515500C0F5500DAF55002CF5500DAF0331F0555),
  (5, 5, 0x7352341F0E, 59, 0x50250255004AF5500DFF4560565500ABF5500DFF050001F450209F5501A1F5501A5F4510515500C0F5500DAF55002CF5500DAF0331F0555),
  (5, 5, 0x7452301F0E, 59, 0x50250255004AF5500DFF450002F05B5500ABF5500DFF050001F450209F5501A1F5501A5F4510515500C0F5500DAF55002CF5500DAF0331F0555),
  (6, 6, 0x7352301F0E03, 75, 0x50250255004AF5500DFF450002F05B5500ABF5500DFF050001F450209F5501A1F5501A5F4510515500C0F5500DAF55002CF5500DAF5504E3F5565504E4F5504E5F5504E6F0331F05555),
  (7, 7, 0x7352301F180E09, 115, 0x50250255004AF5500DFF450035F050139F5500ABF5500DFF05001CF45E5501A1F550091F5500DFF55018AF050107F55B550209F5501A5F4510515500C0F5500DAF55002CF5500DAF55008CF5500DAF550128F556056550139F550087F55E550087F550087F5504E3F55013DF0331F055555),
  (4, 4, 0x7E512A00, 40, 0x550257F5500DFF5500ABF5500DAF55C5500DAF50250255002CF50C5015410331F550),
  (5, 5, 0x7351302A00, 59, 0x550257F5500DFF5504E3F5500DFF55023EF5500ABF5500DAF55C5500DAF5500C0F5500DAF50255002CF50C540002F50B5015410331F5550),
  (5, 5, 0x7E511F0F00, 59, 0x550257F5500DFF5500ABF5500DFF5501A3F5500C0F5500DAF55C5500DAF5504E4F5500DAF50250255004AF50C500001F540209F5410331F5550),
  (6, 6, 0x7351301F0F00, 78, 0x550257F5500DFF5504E3F5500DFF55023EF5500ABF5500DFF5501A3F5501A1F5501A5F55C5500DAF5500C0F5500DAF5504E4F5500DAF5025504EBF50C540002F50B500001F540209F5410331F55550),
  (5, 5, 0x7E51230E00, 59, 0x550257F5500DFF5500ABF5500DFF5501A3F5500C0F5500DAF55C5500DAF5504E6F5500DAF50250255004AF50C5065465410331F5550),
  (6, 6, 0x735130230E00, 78, 0x550257F5500DFF5504E3F5500DFF55023EF5500ABF5500DFF5501A3F5501A1F5501A5F55C5500DAF5500C0F5500DAF5504E6F5500DAF5025504ECF50C540002F50B5065465410331F55550),
  (4, 4, 0x7F512900, 40, 0x550257F5500DFF5500ABF5500DAF55C5500DAF50250255002CF50C5015410331F550),
  (5, 5, 0x7351342900, 59, 0x550257F5500DFF5504E3F5500DFF55023EF5500ABF5500DAF55C5500DAF5500C0F5500DAF50255002CF50C5465065015410331F5550),
  (5, 5, 0x7F511F0E00, 59, 0x550257F5500DFF5500ABF5500DFF5501A3F5500C0F5500DAF55C5500DAF5504E4F5500DAF50250255004AF50C500001F540209F5410331F5550),
  (6, 6, 0x7351341F0E00, 78, 0x550257F5500DFF5504E3F5500DFF55023EF5500ABF5500DFF5501A3F5501A1F5501A5F55C5500DAF5500C0F5500DAF5504E4F5500DAF5025504EFF50C546506500001F540209F5410331F55550),
  (5, 5, 0x7451302900, 59, 0x550257F5500DFF5504E6F5500DFF55023EF5500ABF5500DAF55C5500DAF5500C0F5500DAF50255002CF50C540002F50B5015410331F5550),
  (6, 6, 0x7451301F0E00, 78, 0x550257F5500DFF5504E5F5500DFF55023EF5500ABF5500DFF5501A3F5501A1F5501A5F55C5500DAF5500C0F5500DAF5504E3F5500DAF5025504F0F50C540002F50B500001F540209F5410331F55550),
  (5, 5, 0x7E51290300, 53, 0x550257F5500DFF5500ABF5500DAF55C5500DAF5504E8F550108F5504EEF50250255002CF50C5015415560331F5550),
  (6, 6, 0x735130290300, 75, 0x550257F5500DFF5504E3F5500DFF55023EF5500ABF5500DAF55C5500DAF5500C0F5500DAF5504E5F550108F5504E8F5504EEF50255002CF50C540002F50B5015415560331F55550),
  (6, 6, 0x7E511F0E0300, 75, 0x550257F5500DFF5500ABF5500DFF5501A3F5500C0F5500DAF55C5500DAF5504E4F5500DAF5504E8F550108F5504ECF5504EEF50250255004AF50C500001F540209F5415560331F55550),
  (7, 7, 0x7351301F0E0300, 97, 0x550257F5500DFF5504E3F5500DFF55023EF5500ABF5500DFF5501A3F5501A1F5501A5F55C5500DAF5500C0F5500DAF5504E4F5500DAF5504E6F550108F5504E8F5504ECF5504EEF5025504F3F50C540002F50B500001F540209F5415560331F555550),
  (7, 7, 0x7357301F180E00, 115, 0x550128F5500DFF550144F5500DFF550139F550087F5500ABF5500DFF55E550087F5501A1F550091F5500DFF550087F55C55B550209F5501A5F55013DF5500DAF5500C0F5500DAF550126F5500DAF55008CF5500DAF502556506540035F500139F50001CF54E55006EF500107F5410331F555550),
  (6, 6, 0x7E5129180900, 90, 0x550257F5500DFF5500ABF5500DAF55C5500DAF550091F5500DFF55018AF55008CF5500DAF550139F5500DFF550126F550087F55E5500DAF550087F5504E7F50250255002CF50C5015415504FDF500107F5560331F55550),
  (7, 7, 0x73513029180900, 115, 0x550257F5500DFF5504E3F5500DFF55023EF5500ABF5500DAF55C5500DAF5500C0F5500DAF550091F5500DFF55018AF55B55008CF5500DAF550128F550126F550087F550139F550087F55E5500DAF550087F5504E7F50255002CF50C540035F500139F5015415504FDF500107F5560331F555550),
  (7, 7, 0x7E511F180E0900, 115, 0x550257F5500DFF5500ABF5500DFF5501A3F550091F5500DFF55018AF550209F5500C0F5500DAF55C5500DAF5504E4F5500DAF55008CF5500DAF550139F5500DFF550144F550087F55E550087F550087F5504E7F55013DF50250255004AF50C50001CF54E5504FDF500107F5415560331F555550),
  (8, 8, 0x7351301F180E0900, 140, 0x550257F5500DFF5504E3F5500DFF55023EF5500ABF5500DFF5501A3F5501A1F550091F5500DFF55018AF55B550209F5501A5F55C5500DAF5500C0F5500DAF5504E4F5500DAF55008CF5500DAF550128F5504E6F550087F550139F550087F55E550087F550087F5504E7F55013DF5025504F7F50C540035F500139F50001CF54E5504FDF500107F5415560331F5555550),
  (5, 5, 0x7E51291A09, 65, 0x257F00200A00100C0010000DFF00200018AF000107F0000DAF001000139F0020000EBF00600E001006000621F40000),
  (6, 6, 0x735130291A09, 90, 0x257F0020004E3F00200023EF00A00100C00100D0010000DFF00200018AF000107F00B00B0000DAF001000128F0000EBF006000139F00600E00100600061EF400000),
  (6, 6, 0x7E511F1A0E09, 90, 0x257F00200A0020001A3F0000DFF00200018AF000107F000209F000209F00D00100C0010004E4F0010000DAF001000139F0020000EBF00600E006006000603F00013DF400000),
  (7, 7, 0x7351301F1A0E09, 115, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F0000DFF00200018AF000107F00B00B000209F000209F0001A5F00C00100D0010004E4F0010000DAF001000128F0000EBF006000139F00600E006006000600F00013DF4000000),
  (5, 5, 0x7353301F0F, 59, 0xDFF0020000C7F002000084F00B00A002000083F000209F0001A1F0001A5F0000DAF00100D0010000A9F00140000),
  (5, 5, 0x735330230E, 59, 0xDFF0020000C7F002000084F00B00A002000087F0060001A1F0001A5F0000DAF00100D0010000A9F00140000),
  (5, 5, 0x7353341F0E, 59, 0xDFF0020000C7F002000087F00600A002000083F000209F0001A1F0001A5F0000DAF00100D0010000A9F00140000),
  (5, 5, 0x7453301F0E, 59, 0xDFF0020000C7F002000084F00B00A002000083F000209F0001A1F0001A5F0000DAF00100D0010000A9F00140000),
  (6, 6, 0x7353301F0E03, 75, 0xDFF0020000C7F002000084F00B00A002000083F000209F0001A1F0001A5F0000DAF00100D0010000A9F0010004E3F000087F0004E4F0004E5F0004E6F400000),
  (7, 7, 0x7353301F180E09, 115, 0xDFF0020000C7F0020000B7F000139F00A00200009EF00E0001A1F00900200018AF000107F00B000209F0001A5F0000DAF00100D0010000A9F001008001000128F000087F006000139F00600E0060060004E3F00013DF4000000),
  (4, 4, 0x7E512A01, 40, 0x257F00200A00100C0010000DFF0020000A9F00C0000DAF0014000),
  (5, 5, 0x7351302A01, 59, 0x257F0020004E3F00200023EF00A00100C00100D0010000DFF0000A9F00C000084F00B0000DAF00140000),
  (5, 5, 0x7E511F0F01, 59, 0x257F00200A0020001A3F00D00100C0010004E4F0010000DFF0020000C7F00C000083F000209F0000DAF40000),
  (6, 6, 0x7351301F0F01, 78, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F0001A5F00C00100D0010004E4F0010000DFF0004EBF00C000084F00B000083F000209F0000DAF400000),
  (5, 5, 0x7E51230E01, 59, 0x257F00200A0020001A3F00D00100C0010004E6F0010000DFF0020000C7F00C000087F0060000DAF40000),
  (6, 6, 0x735130230E01, 78, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F0001A5F00C00100D0010004E6F0010000DFF0004ECF00C000084F00B000087F0060000DAF400000),
  (4, 4, 0x7F512901, 40, 0x257F00200A00100C0010000DFF0020000A9F00C0000DAF0014000),
  (5, 5, 0x7351342901, 59, 0x257F0020004E3F00200023EF00A00100C00100D0010000DFF0000A9F00C000087F0060000DAF00140000),
  (5, 5, 0x7F511F0E01, 59, 0x257F00200A0020001A3F00D00100C0010004E4F0010000DFF0020000C7F00C000083F000209F0000DAF40000),
  (6, 6, 0x7351341F0E01, 78, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F0001A5F00C00100D0010004E4F0010000DFF0004EFF00C000087F006000083F000209F0000DAF400000),
  (5, 5, 0x7451302901, 59, 0x257F0020004E6F00200023EF00A00100C00100D0010000DFF0000A9F00C000084F00B0000DAF00140000),
  (6, 6, 0x7451301F0E01, 78, 0x257F0020004E5F00200023EF00A0020001A3F0001A1F0001A5F00C00100D0010004E3F0010000DFF0004F0F00C000084F00B000083F000209F0000DAF400000),
  (5, 5, 0x7E51290301, 53, 0x257F00200A00100C0010004E8F000108F0004EEF0000DFF0020000A9F00C0000DAF001000087F40000),
  (6, 6, 0x735130290301, 75, 0x257F0020004E3F00200023EF00A00100C00100D0010004E5F000108F0004E8F0004EEF0000DFF0000A9F00C000084F00B0000DAF001000087F400000),
  (6, 6, 0x7E511F0E0301, 75, 0x257F00200A0020001A3F00D00100C0010004E4F0010004E8F000108F0004ECF0004EEF0000DFF0020000C7F00C000083F000209F0000DAF000087F400000),
  (7, 7, 0x7351301F0E0301, 97, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F0001A5F00C00100D0010004E4F0010004E6F000108F0004E8F0004ECF0004EEF0000DFF0004F3F00C000084F00B000083F000209F0000DAF000087F4000000),
  (7, 7, 0x7357301F180E01, 115, 0x128F002000144F002000139F00600A00200E0060001A1F00900200600C00B000209F0001A5F00013DF00100D001000126F0010080010000DFF000087F0060000B7F000139F00009EF00E0000EBF000107F0000DAF4000000),
  (6, 6, 0x7E5129180901, 90, 0x257F00200A00100C00100900200018AF008001000139F002000126F00600E0010060004E7F0000DFF0020000A9F00C0000DAF0010004FDF000107F000087F400000),
  (7, 7, 0x73513029180901, 115, 0x257F0020004E3F00200023EF00A00100C00100D00100900200018AF00B008001000128F000126F006000139F00600E0010060004E7F0000DFF0000A9F00C0000B7F000139F0000DAF0010004FDF000107F000087F4000000),
  (7, 7, 0x7E511F180E0901, 115, 0x257F00200A0020001A3F00900200018AF000209F00D00100C0010004E4F001008001000139F002000144F00600E0060060004E7F00013DF0000DFF0020000C7F00C00009EF00E0004FDF000107F0000DAF000087F4000000),
  (8, 8, 0x7351301F180E0901, 140, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F00900200018AF00B000209F0001A5F00C00100D0010004E4F001008001000128F0004E6F006000139F00600E0060060004E7F00013DF0000DFF0004F7F00C0000B7F000139F00009EF00E0004FDF000107F0000DAF000087F40000000),
  (6, 6, 0x51401F1C0E02, 84, 0x4AFF7C04AFF0414F01A3F04C5F04AFFE04AFF03FBF018AF04AFF3B04AFF04AFF0139F73B04AFF047AF0209F0414F3B04AFF04AFF016DF04AFF04AFF023EF704AFF01BBF04C8F04AFF0139F0414F04AFF01A1F04AFF04AFF0223F304AFFB047AF04AFF0002F04AFF04AFF0036F04AFF0204AFF04AFF270904AFF0A0414F4204AFF04AFF930204AFF4104ACF70414F304AFF0),
  (6, 6, 0x58401F180902, 84, 0x4AFF701BBF04AFF04C8F0139F04AFF0414F01A1F04AFF04AFF0223F04C5F04AFFE04AFF3B04AFF047AF0002F04AFF04AFF0107F04AFF047AF0209F04AFF03AEF013DF04AFF0399F0128F04AFF04AFF0139F70399F01BBF04AFF0399F0128F0414F03AEF015CF04AFF04AFF016DF30399FB04AFF4104AFF0104AFF04AFF270904AFF0A0414F4204AFF04AFF930204AFF04AFF604ACF70414F30399F0),
  (7, 7, 0x51401F180E0902, 106, 0x4AFF7C04AFF0414F01A3F04C5F04AFFE04AFF03FBF018AF04AFF04AFF0107F04AFF047AF0209F04AFF04AFF04E3F04AFF04AFF023EF704AFF01BBF04C8F04AFF0139F0414F04AFF01A1F04AFF04AFF0223F304AFFB047AF04AFF0002F04AFF04AFF013AF04AFF0399F0128F04AFF04AFF0139F70399F01BBF04AFF0399F0128F0414F03AEF015CF04AFF04AFF04E4F30399FB04AFF03AEF013DF04AFF04AFF0036F04AFF0204AFF04AFF270904AFF0A0414F4204AFF04AFF930204AFF4104AFF04AFF604ACF70414F304AFF0399F0),
  (7, 7, 0x51401F1C0E0100, 115, 0x4AFF7C04AFF0414F01A3F04C5F04AFFE04AFF03FBF018AF04AFF3B04AFF04AFF0139F73B04AFF047AF0209F0414F3B04AFF04AFF016DF04AFF04AFF023EF704AFF01BBF04C8F04AFF0139F0414F04AFF01A1F04AFF04AFF0223F304AFFB047AF04AFF0002F04AFF04AFF00B8F04AFF500DFF04AFF04AFF00DFF750091F04AFF500ABF0414F0331F00DFF04AFF04AFF0091F3500DFF04AFF0331F00DAF04AFF04AFF0036F04AFF0204AFF04AFF270904AFF0A0414F4204AFF04AFF930204AFF4104AFF04AFF04E5F04ACF70414F304AFF50),
  (7, 7, 0x58401F18090100, 115, 0x4AFF701BBF04AFF04C8F0139F04AFF0414F01A1F04AFF04AFF0223F04C5F04AFFE04AFF3B04AFF047AF0002F04AFF04AFF0107F04AFF047AF0209F04AFF03AEF013DF04AFF0399F0128F04AFF04AFF0139F70399F01BBF04AFF0399F0128F0414F03AEF015CF04AFF04AFF016DF30399FB04AFF0331F00DAF04AFF500DAF04AFF04AFF00DFF750091F04AFF500ABF0414F0331F00DFF04AFF04AFF0091F3500DFF04AFF04AFF0087F04AFF4104AFF0104AFF04AFF270904AFF0A0414F4204AFF04AFF930204AFF04AFF604AFF04AFF04E5F04ACF70414F30399F50),
  (8, 8, 0x51401F180E090100, 140, 0x4AFF7C04AFF0414F01A3F04C5F04AFFE04AFF03FBF018AF04AFF04AFF0107F04AFF047AF0209F04AFF04AFF04E3F04AFF04AFF023EF704AFF01BBF04C8F04AFF0139F0414F04AFF01A1F04AFF04AFF0223F304AFFB047AF04AFF0002F04AFF04AFF013AF04AFF0399F0128F04AFF04AFF0139F70399F01BBF04AFF0399F0128F0414F03AEF015CF04AFF04AFF04E4F30399FB04AFF03AEF013DF04AFF04AFF00B8F04AFF500DFF04AFF04AFF00DFF750091F04AFF500ABF0414F0331F00DFF04AFF04AFF0091F3500DFF04AFF0331F00DAF04AFF04AFF0087F04AFF04AFF0036F04AFF0204AFF04AFF270904AFF0A0414F4204AFF04AFF930204AFF4104AFF04AFF604AFF04AFF04E5F04ACF70414F304AFF0399F50),
  (5, 5, 0x7C51402209, 62, 0x18AF00A000107F00A00C0020010001A3F001001008000128F00A00013AF00013DF000139F0001BBF00600130000),
  (5, 5, 0x8351221809, 62, 0xC00A0010080001A3F001000107F00A00018AF008001000139F00A00013AF00013DF00600100000BF00B70000),
  (6, 6, 0x735140221809, 84, 0x23EF00A0004E3F00A00C0020010001A3F0010010080004E4F00A00018AF000107F008001000128F00013AF00013DF000139F0001BBF00600100000BF00B04AFF00000),
  (6, 6, 0x7351401F1C02, 84, 0x4AFF04AFF023EF04AFF04AFF01A5F04AFF04C8F0159F04AFF70139F04AFF7C04AFF04AFF0223F04AFF0414F01A1F04AFF0414F01A3F04C5F04AFFE04AFF047AF0128F04AFF3B04AFF03FBF018AF04AFF3B04AFF04AFF0139F73B04AFF047AF0209F0414F3B04AFF0204AFF04AFF0036F04AFF0104AFF04AFF170804AFF0000BF0414F4104AFF04AFF830104AFF04ACF70414F30),
  (5, 5, 0x8351271802, 62, 0x704C8FC704C8FE04C8F04C8FE704C8F01BBF04C8F04C8F01A3F04C8F04C8F0224F04C8F047AF0107F73B04C8F03FBF018AF04C8F047AF0209F04C8F3B04C8F0170804C8F04C8F0036F04C8F0104C8F0604C8F4104C8F04C8F8301704C5F04C8F30),
  (6, 6, 0x735140271802, 84, 0x399F0399F023EF0399F0399F0128F0399F04C8F04E3F0399F7E0399F7C0399F0399F0128F0399F0399F013DF0399F0399F01A3F0399F0399F013DF04C5F0399FE70399F01BBF0399F047AF010FF0399F3B0399F03FBF018AF0399F0399F0107F0399F047AF0209F0399F3B0399F020399F0399F0036F0399F010399F0399F17080399F060399F410399F0399F830104AFF0399F70399F30),
  (6, 6, 0x7C51401F0902, 84, 0x47AF047AF018AF3047AFB047AF047AF0107F3047AFB047AF047AFC047AF047AF0209F3047AFB047AF047AF01A3F047AF047AFE047AF047AF0128F3047AFB047AF047AF013AF047AF047AF013DF047AF047AF0139F047AF047AF01BBF047AF047AF010FF047AF047AF0209F047AF02301047AF047AF0036F047AF01047AF047AF1047AF08047AF004E8F047AF41047AF047AF63047AF047AF047DF047AF0),
  (6, 6, 0x83511F180902, 84, 0x704C8FC704C8F0139F04C8F04C8FE704C8FE04C8F04C8F01A3F04C8F047AF0107F73B04C8F03FBF018AF04C8F047AF0209F04C8F04C8F0139F704C8F01BBF04C8F04C8F013AF04C8F04C8F013DF04C8F04C8F04E5F04C8F04C8F0224F04C8F04C8F0159F304C8FB04C8F0170804C8F04C8F0036F04C8F0104C8F004E8F04C8F4104C8F04C8F830104C8F04C8F6704C5F04C8F304C8F0),
  (7, 7, 0x7351401F180902, 106, 0x4AFF04AFF023EF04AFF04AFF01A5F04AFF04C8F04E3F04AFF70139F04AFF7C04AFF04AFF0223F04AFF0414F01A1F04AFF0414F01A3F04C5F04AFFE04AFF047AF04E4F04AFF3B04AFF03FBF018AF04AFF04AFF0107F04AFF047AF0209F04AFF0399F0128F04AFF04AFF013AF04AFF0399F013DF04AFF04AFF0139F70399F01BBF04AFF0399F04E5F0414F03AEF013DF04AFF04AFF04E7F30399FB04AFF0204AFF04AFF0036F04AFF0104AFF04AFF170804AFF004E8F0414F4104AFF04AFF830104AFF04AFF604AFF04ACF70414F30399F0),
  (6, 6, 0x7C5140200901, 90, 0x18AF00A000107F00A00C0020010001A3F001001008000128F00A00013AF00013DF000139F0001BBF0060010000DFF0000DAF0000B8F0000DAF0000DAF00008CF0004EBF001000087F300000),
  (6, 6, 0x835120180901, 90, 0xC00A0010080001A3F001000107F00A00018AF008001000139F00A00013AF00013DF00600100000BF00B0000DAF00008CF0000B8F0000DAF0004EBF00100008CF0000DAF000087F700000),
  (7, 7, 0x73514020180901, 115, 0x23EF00A0004E3F00A00C0020010001A3F0010010080004E4F00A00018AF000107F008001000128F00013AF00013DF000139F0001BBF00600100000BF00B0000DFF0000B8F0000DAF0000DAF00008CF0004EBF00100008CF0000DAF000087F04AFF000000),
  (6, 6, 0x7C5140210900, 90, 0x55018AF5500ABF550107F5500ABF55C5500DFF5500DAF5501A3F5500DAF5500DAF55008CF550128F5500ABF55013AF55013DF550139F5501BBF550087F5500DAF502501550036F5015515085004EEF541556355550),
  (6, 6, 0x835121180900, 90, 0x55C5500ABF5500DAF55008CF5501A3F5500DAF550107F5500ABF55018AF55008CF5500DAF550139F5500ABF55013AF55013DF550087F5500DAF550088F55B501508550036F5015004EEF541558501556755550),
  (7, 7, 0x73514021180900, 115, 0x55023EF5500ABF5504E3F5500ABF55C5500DFF5500DAF5501A3F5500DAF5500DAF55008CF5504E4F5500ABF55018AF550107F55008CF5500DAF550128F55013AF55013DF550139F5501BBF550087F5500DAF550088F55B502550036F5015515085004EEF54155850155604AFF555550),
  (7, 7, 0x7351401F1C0100, 115, 0x4AFF04AFF023EF04AFF04AFF01A5F04AFF04C8F0159F04AFF70139F04AFF7C04AFF04AFF0223F04AFF0414F01A1F04AFF0414F01A3F04C5F04AFFE04AFF047AF0128F04AFF3B04AFF03FBF018AF04AFF3B04AFF04AFF0139F73B04AFF047AF0209F0414F3B04AFF500DFF04AFF04AFF00B8F04AFF500DAF04AFF04AFF00DAF75008CF04AFF50088F0414F0331F00DAF04AFF04AFF008CF3500DAF04AFF0204AFF04AFF0036F04AFF0104AFF04AFF170804AFF0000BF0414F4104AFF04AFF830104AFF04AFF04EEF04AFF04ACF70414F350),
  (6, 6, 0x835127180100, 90, 0x704C8FC704C8FE04C8F04C8FE704C8F01BBF04C8F04C8F01A3F04C8F04C8F0224F04C8F047AF0107F73B04C8F03FBF018AF04C8F047AF0209F04C8F3B04C8F500DAF75008CF04C8F04C8F00B8F04C8F500DAF04C8F50087F04C8F0331F00DAF04C8F04C8F008CF3500DAF04C8F0170804C8F04C8F0036F04C8F0104C8F0604C8F4104C8F04C8F830104C8F04C8F04EEF704C5F04C8F350),
  (7, 7, 0x73514027180100, 115, 0x399F0399F023EF0399F0399F0128F0399F04C8F04E3F0399F7E0399F7C0399F0399F0128F0399F0399F013DF0399F0399F01A3F0399F0399F013DF04C5F0399FE70399F01BBF0399F047AF010FF0399F3B0399F03FBF018AF0399F0399F0107F0399F047AF0209F0399F3B0399F500DFF0399F0399F00B8F0399F500DAF0399F0399F00DAF75008CF0399F50087F0399F0331F00DAF0399F0399F008CF3500DAF0399F020399F0399F0036F0399F010399F0399F17080399F060399F410399F0399F83010399F0399F04EEF04AFF0399F70399F350),
  (7, 7, 0x7C51401F090100, 115, 0x47AF047AF018AF3047AFB047AF047AF0107F3047AFB047AF047AFC047AF047AF0209F3047AFB047AF047AF01A3F047AF047AFE047AF047AF0128F3047AFB047AF047AF013AF047AF047AF013DF047AF047AF0139F047AF047AF01BBF047AF047AF010FF047AF047AF0209F047AF500DFF3500DAF047AF047AF00B8F047AF500DAF047AF047AF00DAF047AF5008CF047AF504E8F047AF0331F00DAF047AF047AF0087F047AF02301047AF047AF0036F047AF01047AF047AF1047AF08047AF004EBF047AF41047AF047AF6047AF047AF04EEF3047AF047AF047DF047AF50),
  (7, 7, 0x83511F18090100, 115, 0x704C8FC704C8F0139F04C8F04C8FE704C8FE04C8F04C8F01A3F04C8F047AF0107F73B04C8F03FBF018AF04C8F047AF0209F04C8F04C8F0139F704C8F01BBF04C8F04C8F013AF04C8F04C8F013DF04C8F04C8F04E5F04C8F04C8F0224F04C8F04C8F0159F304C8FB04C8F500DAF75008CF04C8F04C8F00B8F04C8F500DAF04C8F504E8F04C8F0331F00DAF04C8F04C8F008CF3500DAF04C8F04C8F0087F04C8F0170804C8F04C8F0036F04C8F0104C8F004EBF04C8F4104C8F04C8F830104C8F04C8F604C8F04C8F04EEF704C5F04C8F304C8F50),
  (8, 8, 0x7351401F18090100, 140, 0x4AFF04AFF023EF04AFF04AFF01A5F04AFF04C8F04E3F04AFF70139F04AFF7C04AFF04AFF0223F04AFF0414F01A1F04AFF0414F01A3F04C5F04AFFE04AFF047AF04E4F04AFF3B04AFF03FBF018AF04AFF04AFF0107F04AFF047AF0209F04AFF0399F0128F04AFF04AFF013AF04AFF0399F013DF04AFF04AFF0139F70399F01BBF04AFF0399F04E5F0414F03AEF013DF04AFF04AFF04E7F30399FB04AFF500DFF04AFF04AFF00B8F04AFF500DAF04AFF04AFF00DAF75008CF04AFF504E8F0414F0331F00DAF04AFF04AFF008CF3500DAF04AFF04AFF0087F04AFF0204AFF04AFF0036F04AFF0104AFF04AFF170804AFF004EBF0414F4104AFF04AFF830104AFF04AFF604AFF04AFF04EEF04AFF04ACF70414F30399F50),
  (5, 5, 0x7C5140220E, 62, 0x18AF00A000107F00A00C0020020001A3F00900E00900B00A000074F00013DF0001BBF000139F00100130000),
  (6, 6, 0x73514022180E, 84, 0x23EF00A00015CF00A00C0020020001A3F00600E0060004E3F00A00018AF000107F00600B0001A5F000074F00013DF0001BBF000139F00100100B000001F03AEF00000),
  (6, 6, 0x7358401F1802, 84, 0x399F0399F023EF0399F0399F0128F0399F04C8F015CF0399F70139F0399F701BBF0399F04C8F0139F0399F0399F0128F0399F0399F015CF0399F0399F01A1F0399F0399F013DF04C5F0399FE0399F047AF018FF0399F3B0399F3B0399F047AF0002F0399F0399F0107F0399F047AF0209F0399F020399F410399F010399F0399F0035F7060399F00074F0399F460399F0399F630B03AEF0399F70399F30),
  (6, 6, 0x7C51401F0E02, 84, 0x47AF047AF018AF3047AFB047AF047AF0107F3047AFB047AF047AFC047AF047AF0209F3047AFB047AF047AF01A3F047AF047AFE3047AFB047AF047AF0002F047AF047AF018FF047AF047AF013DF047AF047AF01BBF047AF047AF0139F047AF047AF01A1F047AF047AF0209F047AF02302047AF047AF0036F047AF09047AF047AF0035F047AF09047AF004E5F047AF49047AF413047AF047AF047DF047AF0),
  (7, 7, 0x7351401F180E02, 106, 0x399F0399F023EF0399F0399F0128F0399F04C8F015CF0399F70139F0399F7C0399F0399F0128F0399F0399F015CF0399F0399F01A3F04C5F0399FE0399F047AF04E3F0399F3B0399F03FBF018AF0399F0399F0107F0399F047AF0209F0399F0399F01A5F0399F0399F04E4F0399F0399F013DF70399F01BBF04C8F0399F0139F0399F0399F01A1F0399F0399F013DF30399FB047AF0399F0002F0399F020399F0399F0036F0399F060399F0399F0035F7060399F004E5F0399F460399F0399F630B0399F4103AEF0399F70399F30399F0),
  (6, 6, 0x7C5140200E01, 90, 0x18AF00A000107F00A00C0020020001A3F00900E00900B00A000074F00013DF0001BBF000139F0010010000DFF0000DFF0000B8F000091F0000B7F000091F0004E7F0090000DAF300000),
  (7, 7, 0x73514020180E01, 115, 0x23EF00A00015CF00A00C0020020001A3F00600E0060004E3F00A00018AF000107F00600B0001A5F000074F00013DF0001BBF000139F00100100B000001F0000DFF0000B8F000087F0000B7F000087F0004E7F006000087F00B0000DAF03AEF000000),
  (6, 6, 0x7C5140210E00, 90, 0x55018AF5500ABF550107F5500ABF55C5500DFF5500DFF5501A3F550091F55E550091F55B5500ABF5500F1F55013DF5501BBF550139F5500DAF5500DAF502502550036F509550035F5095004E9F549541355550),
  (7, 7, 0x73514021180E00, 115, 0x55023EF5500ABF55015CF5500ABF55C5500DFF5500DFF5501A3F550087F55E550087F5504E3F5500ABF55018AF550107F550087F55B5501A5F5500F1F55013DF5501BBF550139F5500DAF5500DAF55B550002F502550036F506550035F5065004E9F54655650B54103AEF555550),
  (7, 7, 0x7358401F180100, 115, 0x399F0399F023EF0399F0399F0128F0399F04C8F015CF0399F70139F0399F701BBF0399F04C8F0139F0399F0399F0128F0399F0399F015CF0399F0399F01A1F0399F0399F013DF04C5F0399FE0399F047AF018FF0399F3B0399F3B0399F047AF0002F0399F0399F0107F0399F047AF0209F0399F500DFF0399F0331F00DAF0399F500DAF0399F0399F00B7F750087F0399F500F1F0399F0331F0087F0399F0399F0087F35B0399F020399F410399F010399F0399F0035F7060399F00074F0399F460399F0399F630B0399F0399F04E9F03AEF0399F70399F350),
  (7, 7, 0x7C51401F0E0100, 115, 0x47AF047AF018AF3047AFB047AF047AF0107F3047AFB047AF047AFC047AF047AF0209F3047AFB047AF047AF01A3F047AF047AFE3047AFB047AF047AF0002F047AF047AF018FF047AF047AF013DF047AF047AF01BBF047AF047AF0139F047AF047AF01A1F047AF047AF0209F047AF500DFF3500DFF047AF047AF00B8F047AF50091F047AF047AF00B7F047AF50091F047AF504E5F047AF0331F0091F047AF0331F00DAF047AF02302047AF047AF0036F047AF09047AF047AF0035F047AF09047AF004E7F047AF49047AF41047AF047AF04E9F3047AF047AF047DF047AF50),
  (8, 8, 0x7351401F180E0100, 140, 0x399F0399F023EF0399F0399F0128F0399F04C8F015CF0399F70139F0399F7C0399F0399F0128F0399F0399F015CF0399F0399F01A3F04C5F0399FE0399F047AF04E3F0399F3B0399F03FBF018AF0399F0399F0107F0399F047AF0209F0399F0399F01A5F0399F0399F04E4F0399F0399F013DF70399F01BBF04C8F0399F0139F0399F0399F01A1F0399F0399F013DF30399FB047AF0399F0002F0399F500DFF0399F0399F00B8F0399F50087F0399F0399F00B7F750087F0399F504E5F0399F0331F0087F0399F0399F0087F35B0399F0331F00DAF0399F020399F0399F0036F0399F060399F0399F0035F7060399F004E7F0399F460399F0399F630B0399F410399F0399F04E9F03AEF0399F70399F30399F50),
  (4, 4, 0x7358471F, 37, 0x23EF00100200A00100D00A0020001A1F001000209F4000),
  (5, 5, 0x7358401F17, 56, 0x23EF00100200900100800A0020001A1F00100E0090020080010004E3F000209F40000),
  (6, 6, 0x8B7358401F18, 81, 0x100600023EF0010001BBF0060020090010080001A1F00600A0020001A1F00100E0060004E3F009002008001000107F000209F040000),
  (5, 5, 0x7351471F0E, 53, 0x23EF00200200A00C00A0020001A3F000209F0001A5F0004E5F00100100D0001A1F00140000),
  (6, 6, 0x7351401F170E, 75, 0x23EF00200200900C00A0020001A3F00E00900200018AF0004E3F000209F0001A5F0004E5F0010010080001A1F001008001400000),
  (7, 7, 0x8B7351401F180E, 100, 0x23EF00600023EF0020001BBF00600200900C0001A1F00600A0020001A3F00E0060004E3F00900200018AF000107F000209F0001A5F0004E5F0010010080001A1F0010080010400000),
  (6, 6, 0x7A7351402718, 81, 0x23EF00100023EF00200100800200900C00600100A0020001A3F00600E00600800100900200018AF000107F00600B004AFF0000),
  (7, 7, 0x7A7351401F1809, 100, 0x23EF00100023EF00200100800200900C000223F00100A0020001A3F00E00800100900200018AF000107F000209F000128F00013AF006000139F0060004E3F00600600B004AFF00000),
  (6, 6, 0x73715140270E, 78, 0x200900023EF00200200900C00A0020001A1F0060001A3F00600E0060001A5F00100800016EF00100100800013DF001400000),
  (5, 5, 0x737258401F, 50, 0x200900023EF00100100800200900100800A0020001A1F00100E40000),
  (6, 6, 0x737251401F0E, 66, 0x200900023EF00200200900C00A0020001A3F00E0001A5F0010080004E3F0010010080001A1F001400000),
  (6, 6, 0x737158401F09, 78, 0x200900023EF00100100800200900100800A0020001A1F00100E000128F0004E4F00600013DF001000139F00600016EF006400000),
  (7, 7, 0x737151401F0E09, 97, 0x200900023EF00200200900C00A0020001A3F00E0001A5F0010080004E3F0010010080001A1F001000128F0004E4F00600013AF006000139F0060004E6F00600013DF4000000),
  (6, 6, 0x737058401809, 78, 0x200A00023EF001001000223F002009001008009002008001000107F000128F0060001A1F00013DF001000139F00600600B400000),
  (7, 7, 0x73705140180E09, 97, 0x200A00023EF00200200900C00900200018AF000107F0001A5F001000223F0004E3F001001008008001000128F0060001A1F00013AF006000139F00600600B00013DF4000000),
  (6, 6, 0x73655127180E, 78, 0x900200023EF00200A0020060001BBF0001A3F00600900200018AF00600B0001A5F00800100016EF00100013DF001008001400000),
  (6, 6, 0x7365581F1809, 78, 0x900200023EF00100800100A0020001A1F001009002008001000209F000128F0060001BBF00013DF00100016EF00600600B400000),
  (7, 7, 0x7365511F180E09, 97, 0x900200023EF00200A0020001A3F00900200018AF000209F0001A5F0080010004E3F0010001A1F001008001000128F0060001BBF00013AF0060004E4F00600600B00013DF4000000),
  (6, 6, 0x73504027180E, 78, 0x2000121F00200900A00200600023EF00E006009002000107F00600B0001A5F00100023EF00100800013DF001008001400000),
  (7, 7, 0x7350401F180E09, 97, 0x200013AF00200900A00200E009002000107F000209F0001A5F00100023EF0010080001A1F001008001000128F00600023EF000139F0060004E3F00600600B00013DF4000000),
  (6, 6, 0x51402718150E, 81, 0x44C4401A3F44644E44644018AF440107F44644B440121F40244240940A44244940244016EF44144144844013DF4414484414444004AFF),
  (6, 6, 0x58401F181509, 81, 0x4414484401A1F44144E448441440107F440209F44140244240940A44244940244013DF441440139F44644016EF44644644B04ACF44404),
  (7, 7, 0x51401F18150E09, 100, 0x44C4401A3F44E44018AF440107F440209F44013AF40244240940A4424494024404E3F4414414484401A1F44144844144013AF446440139F4464404E4F44644644B44013DF4444004AFF4),
  (6, 6, 0x7358401F1814, 84, 0x23EF0020020090001BBF000139F00A0020001A1F00013DF00E00900200B000002F000107F000209F000128F00013DF006000139F0060001A1F006006000002F400000),
  (6, 6, 0x8A51401F1814, 78, 0x23EF00200200900C00A0020001A3F00E00900200018AF000107F000209F000128F00200013AF006000139F0060001A1F006006000002F04AFF00000),
  (7, 7, 0x7351401F18140E, 103, 0x23EF00200200900C00A0020001A3F00E00900200018AF000107F000209F000128F00013AF006000139F0060001A1F006006000002F0004E3F0004E4F00013DF0001BBF000139F0001A1F00013DF00B000002F4000000),
  (6, 6, 0x7351401F1C14, 84, 0x23EF00200200900C00A0020001A3F00E00900200018AF00B000139F00B000209F00B0001A5F000108F0010010080001A1F001008001400000),
  (6, 6, 0x735140271814, 84, 0x23EF00200200900C00A0020001A3F00013DF00E0001BBF00900200018AF000107F000209F00B000128F000121F00100100800013DF001008001400000),
  (6, 6, 0x7951401F1814, 78, 0x23EF00200200900C00A0020001A3F00E00900200018AF000107F000209F000128F00100013AF001001008000128F001008001400000),
  (7, 7, 0x7351401F181409, 103, 0x23EF00200200900C00A0020001A3F00E00900200018AF000107F000209F0001A5F00013AF0010010080001A1F0010080010004E3F00013AF00013DF000139F0001BBF0004E4F00013DF0004E5F00B4000000),
  (4, 4, 0x7359481F, 37, 0x23EF00100200A00100D00A0020001A1F001000209F4000),
  (5, 5, 0x7359401F18, 56, 0x23EF00100200900100800A0020001A1F00100E0090020080010004E3F000209F40000),
  (5, 5, 0x7351481F0F, 53, 0x23EF00200200A00C00A0020001A3F000209F0001A5F0004E4F00100100D0001A1F00140000),
  (6, 6, 0x7351401F180F, 75, 0x23EF00200200900C00A0020001A3F00E00900200018AF0004E3F000209F0001A5F0004E4F0010010080001A1F001008001400000),
  (4, 4, 0x73584823, 40, 0x23EF00100200A00100D00A0020001A1F00100600B4000),
  (5, 5, 0x7358402318, 59, 0x23EF00100200900100800A0020001A1F00100E0090020080010004E3F00600B40000),
  (5, 5, 0x735148230E, 56, 0x23EF00200200A00C00A0020001A3F00600B0001A5F0004E4F00100100D0001A1F00140000),
  (6, 6, 0x73514023180E, 78, 0x23EF00200200900C00A0020001A3F00E00900200018AF0004E3F00600B0001A5F0004E4F0010010080001A1F001008001400000),
  (5, 5, 0x7358441F18, 59, 0x23EF00100200900100800A0020001A1F00100E00900200800100600B000209F40000),
  (6, 6, 0x7351441F180E, 78, 0x23EF00200200900C00A0020001A3F00E00900200018AF00600B000209F0001A5F0004E3F0010010080001A1F001008001400000),
  (5, 5, 0x7355481F0E, 56, 0x23EF00200200A00600B00A0020001A3F000209F0001A5F0004ECF00100100D0001A1F00140000),
  (6, 6, 0x7355401F180E, 78, 0x23EF00200200900C00A0020001A3F00E00900200600B0004E3F000209F0001A5F0004ECF0010010080001A1F001008001400000),
  (4, 4, 0x7458481F, 37, 0x23EF00100200A00100D00A0020001A1F001000209F4000),
  (5, 5, 0x7458401F18, 56, 0x23EF00100200900100800A0020001A1F00100E0090020080010004E3F000209F40000),
  (5, 5, 0x7451481F0E, 53, 0x23EF00200200A00C00A0020001A3F000209F0001A5F0004E4F00100100D0001A1F00140000),
  (6, 6, 0x7451401F180E, 75, 0x23EF00200200900C00A0020001A3F00E00900200018AF0004E3F000209F0001A5F0004E4F0010010080001A1F001008001400000),
  (5, 5, 0x7358481F03, 47, 0x23EF00100200A00100D00A0020001A1F001000209F0004E6F0004F2F0004EEF40000),
  (6, 6, 0x7358401F1803, 69, 0x23EF00100200900100800A0020001A1F00100E0090020080010004E3F000209F0004E6F0004F2F0004EBF0004EEF400000),
  (6, 6, 0x7351481F0E03, 66, 0x23EF00200200A00C00A0020001A3F000209F0001A5F0004E4F00100100D0001A1F0010004E6F0004EAF0004EEF0004F2F400000),
  (7, 7, 0x7351401F180E03, 91, 0x23EF00200200900C00A0020001A3F00E00900200018AF0004E3F000209F0001A5F0004E4F0010010080001A1F0010080010004E6F0004EAF0004ECF0004EEF0004F2F4000000),
  (5, 5, 0x735840271C, 65, 0x23EF00100200900100800A0020001A1F00100E00600900200800100E00B00600B40000),
  (6, 6, 0x735140271C0E, 90, 0x23EF00200200900C00A0020001A3F00600E00600900200018AF00B00E00B00600B0001A5F0004E3F0010010080001A1F001008001400000),
  (5, 5, 0x7958401F1C, 62, 0x23EF00100200900100800A0020001A1F00100E009002008001000139F00B000209F00B40000),
  (6, 6, 0x7951401F1C0E, 84, 0x23EF00200200900C00A0020001A3F00E00900200018AF00B000139F00B000209F00B0001A5F0004E3F0010010080001A1F001008001400000),
  (6, 6, 0x7358401F1C09, 84, 0x23EF00100200900100800A0020001A1F00100E009002008001000139F00B000209F00B0004E4F000108F001000139F0060004E6F006400000),
  (7, 7, 0x7351401F1C0E09, 109, 0x23EF00200200900C00A0020001A3F00E00900200018AF00B000139F00B000209F00B0001A5F0004E3F0010010080001A1F0010080010004E4F000108F006000139F0060004E6F0060004FFF4000000),
  (6, 6, 0x736D5140180E, 84, 0x200A00023EF00200023EF0060020090001BBF00600C0090020060001A1F00018AF000107F0001A5F00100600016EF001001008008001400000),
  (5, 5, 0x7351402E2C, 62, 0x23EF00200200900C00900200018AF00B00E00B00A001000108F00100100800800140000),
  (6, 6, 0x7351402C2718, 81, 0x23EF00200200900C00A001000121F00100100800A0020001A3F00013DF00E0001BBF00900200018AF000107F0080010004E3F00B400000),
  (5, 5, 0x8558402718, 62, 0x23EF00100200900100800A00200013DF00100E006009002008001000107F00600B40000),
  (6, 6, 0x735851402718, 81, 0x1A5F0010004E3F00200200900100800C00A00200013DF0010001A3F00600E00600900200800100018AF000107F00600B400000),
  (5, 5, 0x8A58402718, 62, 0x23EF0020020090001BBF00E00A0020001A1F00600E00600900200B000002F000107F00600B04AFF0000),
  (6, 6, 0x73584027180E, 84, 0x23EF0020020090001BBF00E00A0020001A1F00600E00600900200B000002F000107F00600B0004E3F0001BBF00E0001A1F00600B000002F400000),
  (5, 5, 0x8A7C514027, 62, 0x800100020CF00100018AF00B001008000107F00B00C000209F00100600B0001A3F00600E006047AF4000),
  (5, 5, 0x8A83512718, 62, 0x1008000257F00100C00E000224F00100E0060001A3F006008001000107F00B00018AF00600B04C8F4000),
  (6, 6, 0x8A7351402718, 81, 0x23EF00100023EF0001A5F0010080004E3F00E00C00013DF001000223F0060001A3F00600E0060080010004E4F00B00018AF000107F00600B04AFF40000),
  (6, 6, 0x8A514027180E, 81, 0x23EF00200200900C00A0020001A3F00600E00600900200018AF000107F00600B0004E7F00023EF0001BBF00E0001A1F00600B000002F04AFF00000),
  (6, 6, 0x7351402E270E, 84, 0x23EF00200200900C00900200018AF00B00E00B00A002000108F00600E0060001A5F00016EF0010010080080010004ECF001400000),
  (5, 5, 0x736648270E, 62, 0x200900200A000107F00B00A002000107F00600600B0001A5F00100800100D00013DF00140000),
  (6, 6, 0x73514840270E, 81, 0x23EF00200200A00018AF0020090004E3F00A0020001A3F00600600B000107F0060001A5F00016EF00100100D00100800013DF001400000),
  (5, 5, 0x735B48270E, 62, 0x900200200A000107F00E00A0020060001A1F0060001BBF0001A5F00800100100D00013DF00140000),
  (6, 6, 0x73514827180E, 81, 0x23EF00200200A00C00A0020001A3F0060060001BBF0090020004E3F0060001A1F0001A5F00016EF00100100D00013DF001008001400000),
  (5, 5, 0x73665B270E, 62, 0x2009009002000107F00B00A00200E00600600B0001A5F00100800800100013DF00140000),
  (6, 6, 0x735B5140270E, 81, 0x900200020CF002002009000107F0004E3F00A00200600B000108F00600E0060001A5F00800100018AF00100100800013DF001400000),
  (6, 6, 0x735B4027180E, 81, 0x900200200900C00A0020060001A1F00E0060090020004E6F00600018AF0001A5F00800100100800013DF001008001400000),
  (5, 5, 0x837C51270E, 65, 0x200B00C009000257F002000209F0090060020001A3F00600100800800100016EF00100013DF00144000),
  (6, 6, 0x7C735140270E, 84, 0x18AF00B00020CF009000107F00B0004E3F00900C00600B000209F0090001A3F00600E0060080010004EFF00016EF00100100800013DF001440000),
  (5, 5, 0x73664A180E, 59, 0x200900200900E006009002000107F00600B0001A5F00100800100800800140000),
  (6, 6, 0x73514A40180E, 78, 0x23EF0020020090001A3F0060020090004E3F00900200018AF00600B000107F0001A5F00016EF001001008001008008001400000),
  (5, 5, 0x73665E180E, 59, 0x200900A00200E006009002000107F00600B0001A5F00100800013DF00100800140000),
  (5, 5, 0x855E40180E, 62, 0xA00200200900E00600900200600B000107F0001A3F00100013DF00100100800800140000),
  (6, 6, 0x735E5140180E, 78, 0xA0020004E3F00200200900E0060004E4F00900200600B000108F000107F0001A5F00013DF0010001A3F001001008008001400000),
  (6, 6, 0x73665127180E, 81, 0x2009000257F00200A00200E0060004E5F006009002000107F0004ECF00600B0001A5F00100800C00100013DF001008001400000),
  (6, 6, 0x73664027180E, 81, 0x200900200900A0020001A3F0060004E8F00600900200018AF0004F1F00600B0001A5F00100800100800013DF001008001400000),
  (6, 6, 0x83735127180E, 84, 0xC00E000257F00200E006000224F0020001A3F006000107F00B0004EBF00200018AF00600B0010080004F6F00016EF00100013DF001008001440000),
  (6, 6, 0x85514027180E, 81, 0x2009000257F00A0020004E7F00600E00600900200020CF000107F00600B0001A5F0010004FCF00100100800013DF001008001400000),
  (7, 6, 0x73514027180E, 116, 0x4E3F023EF023EF020121F20204E4F209E9004E5F04E6FC0A0223FA026200121F04E7F01A3F0023EF660E04EAFE001BBF660904ECF902B2004EEF04EFF018AF004F1F04F3F0107F0604F5F6001A1FBB004F6F04F7F01A5F004FAF04FCF016EF0023EF11001BBF110E88001A1F04FEF013DF06110B8800002F1140524F00526F00529F00500F00530F00532F),
  (6, 6, 0x735140292718, 87, 0x23EF00200200900C00A001000121F00100100800A0020001A3F006000139F00600013DF00100900200018AF000107F00800100600B400000),
  (5, 5, 0x7358402D27, 62, 0x23EF00100200900100800900200800100E00A00200013DF001000139F00600600B40000),
  (6, 6, 0x735840271F18, 81, 0x23EF00100200900100800A00200013DF001000139F00600A002000121F00100E009002008001000107F00600B0004E3F400000),
  (6, 6, 0x7351402D270E, 84, 0x23EF00200200900C00900200018AF00E00A00200013AF006000139F00600600B0001A5F0004E4F00100100800800100013DF001400000),
  (7, 7, 0x735140271F180E, 106, 0x23EF00200200900C00A00200013AF006000139F00600A002000121F00E00900200018AF000107F00600B0004E3F0001A5F0004E4F00100100800013DF0010004E6F0010080014000000),
  (6, 6, 0x735840271809, 84, 0x23EF00100200900100800A0020001A1F00100E0001BBF009002008001000107F000209F00B000128F000121F00100E0001BBF00050CF00B400000),
  (7, 7, 0x73514027180E09, 109, 0x23EF00200200900C00A0020001A3F0001A1F00E0001BBF00900200018AF000107F000209F00B0001A5F0004E3F0010010080001A1F001008001000128F000121F00023EF00E0001BBF00050CF00B000524F4000000),
  (6, 6, 0x735845401F18, 81, 0x23EF00100200900100800200900100800A0020001A1F00100016EF00600E00900200800100600B000107F000209F400000),
  (6, 6, 0x7366451F180E, 84, 0x2009002009000139F00600A00200E0004F4F006009002000107F00600B000209F0001A5F0010080010080001A1F001008001400000),
  (7, 7, 0x735145401F180E, 106, 0x23EF00200200900013AF0060020090004E3F00A0020001A3F0004F4F00600E00900200018AF00600B000107F000209F0001A5F0004E4F0010010080010080001A1F0010080014000000),
  (6, 6, 0x735857401F18, 87, 0x1A5F001000128F00200013DF001002009001008000139F00600A0020001A1F0010001A3F00600E00900200800100600B000107F000209F400000),
  (6, 6, 0x7366571F180E, 84, 0x2009000128F002000139F00600A00200E0004F5F006009002000107F00600B000209F0001A5F00100800013DF0010001A1F001008001400000),
  (6, 6, 0x8557401F180E, 87, 0x128F002002009000139F00600A0020004F5F00600E00900200600B000107F000209F0001A5F00100013DF0010010080001A1F001008001400000),
  (7, 7, 0x735751401F180E, 106, 0x128F0020004E3F002002009000139F0060004E4F00A0020004F5F006000121F00E00900200600B000108F000107F000209F0001A5F00013DF0010004E5F0010010080001A1F0010080014000000),
  (5, 5, 0x7C7958401F, 62, 0x900B00800100013DF001000107F00B000139F009001008000209F00B000209F0090001A1F00100E44000),
  (6, 6, 0x797358401F18, 81, 0x13DF00100023EF001000139F00600015CF000139F001008000223F006000128F00015CF0001A1F00100E00600B0004E3F00B008001000107F000209F440000),
  (6, 6, 0x8A7951401F18, 78, 0x128F00100023EF00100023EF006001008000139F00600C000128F001000223F0060001A3F00E00800100600B00018AF000107F000209F04AFF40000),
  (6, 6, 0x7C7951401F0E, 84, 0x900B00018AF00B00020CF009000107F00B000139F00900C000209F00B000209F0090001A3F00E00800100013DF0004E5F0010010080001A1F001440000),
  (7, 7, 0x797351401F180E, 103, 0x23EF00600023EF000128F000139F00600015CF000139F00C000223F006000128F00015CF0001A3F00E00600B0004E3F00B00018AF000107F000209F00013DF0004E4F0004E5F0010010080001A1F0010080014400000),
  (6, 6, 0x7958401F1809, 81, 0x23EF00100200900100800A0020001A1F00100E009002008001000107F000209F00013AF001000139F0001BBF000128F00015CF000518F00B400000),
  (7, 7, 0x7951401F180E09, 103, 0x23EF00200200900C00A0020001A3F00E00900200018AF000107F000209F0001A5F0004E3F0010010080001A1F00100800100013AF000128F000139F0001BBF000128F00015CF000518F00B000531F4000000),
  (5, 5, 0x735F402D09, 59, 0xA001002009001008009002008001000107F000128F00013DF001000139F00600600B40000),
  (6, 6, 0x7351402D2909, 84, 0x23EF00200200900C00900200018AF000107F00A0010004E3F001001008008001000128F00013AF006000139F00600600B00013DF001400000),
  (5, 5, 0x735F491809, 59, 0xA001002009001008009002008001000107F000128F00E001000139F00600600B40000),
  (6, 6, 0x735149291809, 84, 0x23EF00200200900C00A0010004E3F00100100800900200018AF000107F008001000128F00013AF006000139F00600E00100600B400000),
  (6, 6, 0x735F401F1809, 78, 0xA00100200900100800A0020004E4F009002008001000107F0004E6F000128F00013DF001000139F006000121F00600600B400000),
  (7, 7, 0x735140291F1809, 106, 0x23EF00200200900C00A0010004E3F00100100800A0020001A3F0004E4F00900200018AF000107F0080010004E6F000128F00013AF006000139F00600013DF0010004FCF00600600B4000000),
  (6, 6, 0x734E401F1809, 84, 0x200100200900100800A002000223F00100E009002008001000107F000209F000128F006001000139F00600016EF00600600B04ACF00000),
  (5, 5, 0x8E5A401F18, 56, 0x128F002002009000139F00600A0020001A1F00600E009002006000002F000107F000209F04AFF0000),
  (6, 6, 0x735A58401F18, 81, 0x128F0020004E3F002002009000139F0060001BBF000139F00A0020001A1F0060001A1F00013DF00E009002006000002F00B000002F000107F000209F400000),
  (5, 5, 0x7358492D09, 62, 0x23EF001002009001008009002008001000209F00B000128F00013DF001000139F00600600B40000),
  (6, 6, 0x7358402D1F09, 81, 0x23EF001002009001008009002008001000107F00A0020004ECF0010004E3F000128F00013DF001000139F00600600B000500F006400000),
  (5, 5, 0x7358482D09, 62, 0x23EF00100200A00100D009002008001000209F00E000128F00013DF001006000209F0060001A1F40000),
  (6, 6, 0x7358402D1809, 81, 0x23EF00100200900100800900200800100E0090020080010004E3F000128F00013DF001000139F0060060001A1F006000209F400000),
  (5, 5, 0x7358494809, 62, 0x23EF00100200900100800200A00100D000209F00B000128F00013DF001000107F00600600B40000),
  (6, 6, 0x735848401F09, 81, 0x23EF00100200A00100D00200900100800A0020001A1F001000209F0004E3F000128F00013DF00100600B000107F00600016EF006400000),
  (6, 6, 0x7358481F1809, 81, 0x23EF00100200A00100D00A0020001A1F00100E0090020080010004E6F000128F00013DF0010060001BBF00016EF00600600052FF400000),
  (5, 5, 0x837C581F09, 65, 0x200B001008008001000209F009000209F0020001A1F001000139F00900600200013DF00100016EF00644000),
  (6, 6, 0x7C7358401F09, 84, 0x800100020CF001000107F00B0004E3F009001008000209F00B000209F0090001A1F00100E00600B0004FAF00013DF001000139F00600016EF006440000),
  (6, 6, 0x735849401809, 81, 0x23EF001002009001008002009001008009002008001000209F0004E7F000128F00013DF00100016EF00600E00600600B400000),
  (6, 6, 0x7358491F1809, 81, 0x23EF00100200900100800A0020004F3F001009002008001000107F0004ECF000128F00013DF001000139F00600E00600600B400000),
  (6, 6, 0x8373581F1809, 84, 0x1008000257F00100E00E000224F0020001A1F001000107F00B0004E6F002008001000209F000139F00600015CF00013DF00100016EF00600600B440000),
  (6, 6, 0x8E58401F1809, 81, 0x20090001BBF000139F00A0020001A1F000223F00E00900200B000002F000107F000209F000128F0020004F0F006000139F00600016EF00600600B04AFF00000),
  (7, 6, 0x7358401F1809, 116, 0x4E3F023EF023EF02110204E4F2090139F90101BBF1080139F80A0223FA0201A1F2004F4F01A1F01A1F010223F1004E5F04E6FE0904E7F902B208B8010002F1004E9F04EAF0107F004ECF04EEF0209F004FAF04FEF0128F0013AF04F0F013DF016100139F0506F0139F001BBF6600508F050BF016EF001A1F660052EF660B0535FB4054FF004F2F00554F00557F00559F00562F),
  (6, 6, 0x8558401F1809, 87, 0x23EF00100200900100800A0020001A1F00100E009002008001000107F000209F000128F00200013DF001000139F00600052AF00600600B400000),
  (7, 7, 0x735851401F1809, 106, 0x1A5F0010004E3F00200200900100800C00A0020001A1F0010001A3F00E00900200800100018AF000107F000209F000128F00013DF001000505F006000139F00600052AF00600600B4000000),
  (6, 6, 0x8A58401F1809, 84, 0x23EF0020020090001BBF000139F00A0020001A1F000223F00E00900200B000002F000107F000209F000128F00013AF006000139F00600052AF00600600B04AFF00000),
  (7, 7, 0x7358401F180E09, 109, 0x23EF0020020090001BBF000139F00A0020001A1F000223F00E00900200B000002F000107F000209F0004E3F0001BBF000139F0001A1F000223F00B000002F000128F00013AF006000139F00600052AF00600600B000551F4000000),
  (6, 6, 0x8A7C51401F09, 84, 0x800100020CF00100018AF00B001008000107F00B00C000209F001000209F00B0001A3F00E00013DF00600B00013AF006000139F00600052AF006047AF40000),
  (6, 6, 0x8A83511F1809, 84, 0x1008000257F00100C000139F000224F00100E00E0001A3F008001000107F00B00018AF000209F00013DF000139F00600013AF00600052AF00600600B04C8F40000),
  (7, 7, 0x8A7351401F1809, 103, 0x23EF00100023EF0001A5F0010080004E3F000139F00C0001A1F001000223F0001A1F0001A3F00E0080010004E4F00B00018AF000107F000209F00013DF000504F00013AF006000139F00600052AF00600600B04AFF400000),
  (7, 7, 0x8A51401F180E09, 103, 0x23EF00200200900C00A0020001A3F00E00900200018AF000107F000209F0004E7F00023EF0001BBF000139F0001A1F000223F00B000002F000128F00013AF006000139F00600052AF00600600B000554F04AFF000000),
  (6, 6, 0x7351492D0E09, 81, 0x23EF00200200900C00900200018AF000209F00B0001A5F0004F8F001001008008001000128F00013AF006000139F00600600B00013DF400000),
  (6, 6, 0x735C402D0E09, 81, 0xA00200200900C009002000209F00B000107F0001A5F000502F001001008008001000128F00013AF006000139F00600600B00013DF400000),
  (7, 7, 0x7351402D1F0E09, 103, 0x23EF00200200900C00900200018AF000107F00A0020004E3F0004E4F0001A5F0004F9F001001008008001000502F001000128F00013AF006000139F00600600B000515F00600013DF4000000),
  (6, 6, 0x7351482D0E09, 81, 0x23EF00200200A00C0090020001A3F000209F00E0001A5F0004F9F00100100D008001000128F00013AF006006000209F0060001A1F00013DF400000),
  (6, 6, 0x735B402D0E09, 81, 0x900200200900C009002000209F0001A1F00E0001A5F008001001008008001000128F006000209F000139F00600600018AF00013DF400000),
  (7, 7, 0x7351402D180E09, 103, 0x23EF00200200900C0090020001A3F00E0090020004E3F0004E4F0001A5F0004FAF001001008008001008001000128F00013AF006000139F0060060001A1F006000209F00013DF4000000),
  (6, 6, 0x735149480E09, 81, 0x23EF0020020090001A3F00200A00018AF000209F00B0001A5F0004FAF00100100800100D000128F00013AF006000107F00600600B00013DF400000),
  (6, 6, 0x7366481F0E09, 81, 0x200900200A000107F00B00A0020001A3F000209F0001A5F00100800100D0001A1F001000128F000107F00600600B000530F00600013DF400000),
  (7, 7, 0x735148401F0E09, 103, 0x23EF00200200A00018AF0020090004E3F00A0020001A3F000209F0004E4F0001A5F0004FBF00100100D0010080001A1F001000128F00013AF00600600B000107F006000530F00600013DF4000000),
  (6, 6, 0x735B481F0E09, 81, 0x900200200A000107F000139F00A0020001A3F00E0001A5F00800100100D0001A1F001000128F00600023EF0060001BBF000530F00600013DF400000),
  (7, 7, 0x7351481F180E09, 103, 0x23EF00200200A00C00A0020001A3F00E0090020004E3F0004E9F0001A5F0004FCF00100100D0001A1F001008001000128F00013AF0060060001BBF000530F006006000547F00013DF4000000),
  (6, 6, 0x735C5B400E09, 81, 0xA002009002000209F00B00200900E000107F0001A5F00018AF001008001001008000128F000108F00600600B000139F00600013DF400000),
  (6, 6, 0x73665B1F0E09, 81, 0x2009009002000107F00B00A00200E000209F0001A5F0010080080010001A1F001000128F000139F00600600B000531F00600013DF400000),
  (7, 7, 0x735B51401F0E09, 103, 0x900200020CF002002009000107F0004E3F00A002000209F0004E4F00E0001A5F00800100018AF0010010080001A1F001000128F00600B000108F006000139F006000531F00600013DF4000000),
  (7, 7, 0x735B401F180E09, 103, 0x900200200900C00A0020001A3F00E0090020004E7F0004ECF0001A5F0080010010080001A1F001008001000128F00600023EF000139F006000531F00600600018AF00013DF4000000),
  (6, 6, 0x837C511F0E09, 90, 0x200B00C009000257F002000209F009000209F0020001A3F001008008001000500F0010001A1F001000139F00900600200013AF006000531F00600013DF440000),
  (7, 7, 0x7C7351401F0E09, 109, 0x18AF00B00020CF009000107F00B0004E3F00900C000209F00B000209F0090001A3F00E0080010004F6F000500F0010010080001A1F00100600B000515F00013AF006000139F006000531F00600013DF4400000),
  (6, 6, 0x736649180E09, 81, 0x200900200900E0001A1F00900200018AF000209F0001A5F001008001008008001000128F00E006000531F00600600B00013DF400000),
  (7, 7, 0x73514940180E09, 103, 0x23EF0020020090001A3F0020090004E3F00900200018AF000209F0004EEF0001A5F000501F001001008001008008001000128F00013AF006000531F00600E00600600B00013DF4000000),
  (6, 6, 0x735C49180E09, 81, 0xA00200200900E000139F00900200018AF000107F0001A5F000512F001001008008001000128F00E006000139F00600600B00013DF400000),
  (7, 7, 0x7351491F180E09, 103, 0x23EF00200200900C00A0020004E3F00900200018AF000107F0004F6F0001A5F000502F001001008000512F001008001000128F00013AF006000139F00600E00600600B00013DF4000000),
  (6, 6, 0x73665C180E09, 81, 0x200900A00200E00E009002000107F000209F0001A5F00100800C001008001000128F000139F006000533F00600600B00013DF400000),
  (6, 6, 0x855C40180E09, 84, 0xA00200200900E009002000209F000107F0001A3F0010001A1F001001008008001000128F002000533F006000139F00600600B00013DF400000),
  (7, 7, 0x735C5140180E09, 103, 0xA0020004E3F00200200900E0004E4F009002000209F0004EEF000107F0001A5F0001A1F0010001A3F001001008008001000128F000533F006000121F006000139F00600600B00013DF4000000),
  (7, 7, 0x735C401F180E09, 103, 0xA00200200900C00A0020004E7F00900200018AF000107F0004F9F0001A5F000515F0010010080001A3F001008001000128F00013AF006000139F006000121F00600600B00013DF4000000),
  (7, 7, 0x7366511F180E09, 103, 0x2009000257F00200A00200E0004E6F009002000107F0004EFF000209F0001A5F00100800C0010001A1F001008001000128F000139F006000524F006000534F00600600B00013DF4000000),
  (7, 7, 0x7366401F180E09, 103, 0x200900200900A0020001A3F0004EBF00900200018AF0004F5F000209F0001A5F0010080010080001A1F001008001000128F00013AF006000528F006000534F00600600B00013DF4000000),
  (7, 7, 0x8373511F180E09, 109, 0xC000139F000257F00200E00E000224F0020001A3F000107F00B0004EEF00200018AF000209F001008000500F000508F0010001A1F001008001000139F00600015CF00013AF006000534F00600600B00013DF4400000),
  (7, 7, 0x8551401F180E09, 106, 0x2009000257F00A0020004E8F00E00900200020CF000107F000209F0001A5F001000506F0010010080001A1F001008001000128F002000526F006000139F006000534F00600600B00013DF4000000),
  (8, 7, 0x7351401F180E09, 146, 0x4E3F023EF023EF02013AF20204E4F2090139F9004E5F04E6FC0A0223FA0201A1F2004E7F04E8F01A3F004EBF04EDFE0904EFF902B2004F1F04F2F018AF004F5F04F7F0107F004FAF04FDF0209F00500F0501F01A5F00504F0506F0508F0023EF11001BBF1100139F88001A1F0519F01A1F00223F110B8800002F110051FF0521F0128F0013AF0526F013AF0023EF6600139F052AF0139F001BBF660052DF052FF0534F001A1F6600553F660B0559FB0056DF0571F013DF40574F00577F00579F0057CF0057EF00583F00585F),
  (7, 7, 0x73514020180E09, 115, 0x23EF0000DFF0000DFF000091F00C0020020001A3F0001A1F00E00E000091F0000DFF00018AF000107F000209F00B0001A5F000074F0000DAF0000DAF00008CF00100100008CF0000DAF000128F00013AF000087F000139F000087F006006000087F00B00013DF0331F000000),
  (7, 7, 0x73514027180E00, 115, 0x55023EF5500DFF5500DFF550091F55C5500ABF5500DFF5501A3F550087F55E550087F550091F5500DFF55018AF550107F550087F55B5501A5F55016EF5500DAF5500DAF55008CF55013DF5500DAF55008CF5500DAF502550036F50023EF550035F50E506546550002F50B5410331F555550),
  (7, 7, 0x7358401F180900, 115, 0x55023EF5500DAF5500DFF550091F5500DAF55008CF5500ABF5500DFF5501A1F5500DAF55E550091F5500DFF55008CF5500DAF550107F550209F550128F55013DF5500DAF550139F550087F55016EF550087F550087F55B502541501550035F500139F500074F5401A1F550002F50B5560331F555550),
  (8, 8, 0x7351401F180E0900, 140, 0x55023EF5500DFF5500DFF550091F55C5500ABF5500DFF5501A3F55E550091F5500DFF55018AF550107F550209F5501A5F5504E3F5500DAF5500DAF55008CF5501A1F5500DAF55008CF5500DAF550128F55013AF550087F550139F550087F5504E4F550087F550087F55B55013DF502550036F50023EF550035F500139F5004E5F5401A1F550002F50B5415560331F5555550),
  (7, 7, 0x73514021180E09, 115, 0x23EF00200200900C0000DFF0020001A3F0001A1F00E00E00900200018AF000107F000209F00B0001A5F0000F1F0010010080000DAF001008001000128F00013AF006000139F006000087F00600600B00013DF4000000),
  (7, 7, 0x73514027180E01, 115, 0x23EF00200200900C00A0020001A3F00600E00600900200018AF000107F00600B0001A5F00016EF00100100800013DF0010080010000DFF0000B8F00023EF0000B7F00E000087F006000084F00B0000DAF4000000),
  (7, 7, 0x7358401F180901, 115, 0x23EF00100200900100800A0020001A1F00100E009002008001000107F000209F000128F00013DF001000139F00600016EF00600600B0000DFF0000DAF0010000B7F000139F0000F1F0001A1F000084F00B000087F4000000),
  (8, 8, 0x7351401F180E0901, 140, 0x23EF00200200900C00A0020001A3F00E00900200018AF000107F000209F0001A5F0004E3F0010010080001A1F001008001000128F00013AF006000139F0060004E4F00600600B00013DF0000DFF0000B8F00023EF0000B7F000139F0004E5F0001A1F000084F00B0000DAF000087F40000000),
  (5, 5, 0x5140331E09, 62, 0x44C44023EF40244240844018AF44D440107F44D441041440121F440128F44E440224F44604244013DF44D44034),
  (5, 5, 0x5146331809, 62, 0x44C44D44023EF40144140844018AF440107F44D449041440121F440128F44E44D44604144000CF440209F47044),
  (6, 6, 0x514033180E09, 84, 0x44C44023EF40244240944018AF440107F4490424401A3F44D4404E3F44D4410414404E4F44D440121F440128F44E440224F44604244000CF440209F44013DF44040414F4),
  (6, 6, 0x5140301C0E02, 84, 0x414F7C0414F0414F023EF0444F0414F0139F0414F03FBF018AF0414F30209F0414F0414FE730209F0414F3B0414F3B0414F0414F01A3F0414F0414F01A5F70414F0154F04C8F0414FE0414F0414F01A1F0414F0414F0223F30414F013DF047AF0414F0209F0414F0414F001DF0414F020414F0414F27090414F4000CF0414F020414F0414F93020414F410412F70414F30414F0),
  (5, 5, 0x5146381802, 62, 0x77C77E77023EF7701BBF77E770224F703FBF018AF730107F7047AF0209F73B73B77001DF7017417087467017793010444F7730),
  (6, 6, 0x514038180E02, 84, 0x3AEF7C03AEF03AEF023EF03AEF0399F0128F0444F03AEFE70399F01BBF03AEF03FBF018AF03AEF03AEF0107F03AEF3B0399F3B03AEF03AEF01A3F03AEF03AEF013DF703AEF04E3F04C8F03AEFE03AEF03AEF013DF0399F03AEF0128F303AEF010BF047AF03AEF0209F03AEF03AEF001DF03AEF0203AEF03AEF270903AEF460399F0203AEF03AEF930203AEF4103AEF70399F30414F0),
  (6, 6, 0x5140301E0902, 84, 0x33C33023EF330139F33018AF330209F330107F330209F33B330209F330121F330128F33E330224F33010BF33B33013DF330209F33001DF3023323083404E8F3023413013363303FBF330),
  (6, 6, 0x514630180902, 84, 0x77C77E77023EF770139F77E703FBF018AF730107F7047AF0209F73B770121F770128F77E770224F7704E5F7701BBF770154F370209F77001DF7017417087404E8F7017793017760444F77370),
  (7, 7, 0x514030180E0902, 106, 0x414F7C0414F0414F023EF0444F0414F0139F0414F03FBF018AF0414F0414F0107F0414F3B0414F0414F01A3F0414F0414F01A5F70414F04E3F04C8F0414FE0414F0414F01A1F0414F0414F0223F30414F04E4F047AF0414F0209F0414F0414F0121F0414F0399F0128F0414F0414FE70399F0224F0414F03AEF04E5F0414F0399F0128F0414F0414F04E7F30399F0209F0414F03AEF013DF0414F0414F001DF0414F020414F0414F27090414F404E8F0414F020414F0414F93020414F410414F0414F60412F70414F30414F0399F0),
  (6, 6, 0x5140311E0901, 90, 0x44C44023EF40244240844018AF44D440107F44D441041440121F440128F44E440224F44604244013DF44D44009FF4400DFF4400DFF44008CF4404EBF0424400DAF4400DAF440087F440344),
  (6, 6, 0x514631180901, 90, 0x44C44D44023EF40144140844018AF440107F44D449041440121F440128F44E44D44604144000CF440209F44009FF4400DAF4400DAF44008CF4404EBF041440091F4400DAF440087F470444),
  (7, 7, 0x514031180E0901, 115, 0x44C44023EF40244240944018AF440107F4490424401A3F44D4404E3F44D4410414404E4F44D440121F440128F44E440224F44604244000CF440209F44013DF44009FF4400DFF4400DFF440091F4404EBF042440091F4400DFF4400DAF440087F44040414F44),
  (6, 6, 0x5140321E0900, 90, 0x331F0331FC0331F0331F023EF0331F500DFF0331F0331F00DFF0331F5008CF0331F0331F018AF0331F0331F00C0F0331F0331F0107F0331F0331F00C0F0331F0331F00DAF50331F00DAF0331F0331F0121F0331F0331F0128F0331F0331FE0331F0331F0224F0331F0331F0087F50331F00DFF0331F0331F013DF0331F0331F00C0F0331F0331F001DF0331F020331F0331F20331F080331F404EEF5020331F410331F010331F0331F60331F0331F530331F0),
  (6, 6, 0x514632180900, 90, 0x331F0331FC0331F0331F00C0F0331F0331F023EF0331F500DAF0331F0331F00DAF0331F5008CF0331F0331F018AF0331F0331F0107F0331F0331F00C0F0331F0331F0091F50331F00DAF0331F0331F0121F0331F0331F0128F0331F0331FE0331F0331F00C0F0331F0331F0087F50331F00DAF0331F0331F0089F0331F0331F0209F0331F0331F001DF0331F010331F410331F080331F404EEF5010331F0331F90331F010331F0331F60331F750331F0331F0),
  (7, 7, 0x514032180E0900, 115, 0x331F0331FC0331F0331F023EF0331F500DFF0331F0331F00DFF0331F50091F0331F0331F018AF0331F0331F0107F0331F0331F0091F50331F00DFF0331F0331F01A3F0331F0331F00C0F0331F0331F04E3F0331F0331F00C0F0331F0331F00DAF50331F00DAF0331F0331F04E4F0331F0331F00C0F0331F0331F0121F0331F0331F0128F0331F0331FE0331F0331F0224F0331F0331F0087F50331F00DFF0331F0331F0089F0331F0331F0209F0331F0331F013DF0331F0331F001DF0331F020331F0331F20331F090331F404EEF5020331F0331F90331F020331F410331F0331F60331F0331F50331F0414F0331F0),
  (7, 7, 0x5140301C0E0100, 115, 0x414F7C0414F0414F023EF0444F0414F0139F0414F03FBF018AF0414F30209F0414F0414FE730209F0414F3B0414F3B0414F0414F01A3F0414F0414F01A5F70414F0154F04C8F0414FE0414F0414F01A1F0414F0414F0223F30414F013DF047AF0414F0209F0414F0414F009FF0414F500DFF0414F0414F00DFF750091F0414F0331F0089F0414F500DFF0414F0414F0091F3500DFF0414F0331F00DAF0414F0414F001DF0414F020414F0414F27090414F4000CF0414F020414F0414F93020414F410414F0414F04EEF0412F70414F30414F50),
  (6, 6, 0x514638180100, 90, 0x77C77E77023EF7701BBF77E770224F703FBF018AF730107F7047AF0209F73B73B77009FF7500DAF70331F00DAF75008CF70331F0087F7500DAF770091F3500DAF77001DF7017417087467017793017704EEF0444F77350),
  (7, 7, 0x514038180E0100, 115, 0x3AEF7C03AEF03AEF023EF03AEF0399F0128F0444F03AEFE70399F01BBF03AEF03FBF018AF03AEF03AEF0107F03AEF3B0399F3B03AEF03AEF01A3F03AEF03AEF013DF703AEF04E3F04C8F03AEFE03AEF03AEF013DF0399F03AEF0128F303AEF010BF047AF03AEF0209F03AEF03AEF009FF03AEF500DFF03AEF03AEF00DFF750091F03AEF0331F0087F0399F500DFF03AEF03AEF0091F3500DFF03AEF0331F00DAF03AEF03AEF001DF03AEF0203AEF03AEF270903AEF460399F0203AEF03AEF930203AEF4103AEF03AEF04EEF03AEF70399F30414F50),
  (7, 7, 0x5140301E090100, 115, 0x33C33023EF330139F33018AF330209F330107F330209F33B330209F330121F330128F33E330224F33010BF33B33013DF330209F33009FF3500DFF3300DFF35008CF30331F04E8F3500DFF30331F00DAF3500DAF330087F33001DF3023323083404EBF3023413013363304EEF3303FBF3350),
  (7, 7, 0x51463018090100, 115, 0x77C77E77023EF770139F77E703FBF018AF730107F7047AF0209F73B770121F770128F77E770224F7704E5F7701BBF770154F370209F77009FF7500DAF70331F00DAF75008CF70331F04E8F7500DAF770091F3500DAF770087F77001DF7017417087404EBF7017793017767704EEF0444F773750),
  (8, 8, 0x514030180E090100, 140, 0x414F7C0414F0414F023EF0444F0414F0139F0414F03FBF018AF0414F0414F0107F0414F3B0414F0414F01A3F0414F0414F01A5F70414F04E3F04C8F0414FE0414F0414F01A1F0414F0414F0223F30414F04E4F047AF0414F0209F0414F0414F0121F0414F0399F0128F0414F0414FE70399F0224F0414F03AEF04E5F0414F0399F0128F0414F0414F04E7F30399F0209F0414F03AEF013DF0414F0414F009FF0414F500DFF0414F0414F00DFF750091F0414F0331F04E8F0414F500DFF0414F0414F0091F3500DFF0414F0331F00DAF0414F0414F0087F0414F0414F001DF0414F020414F0414F27090414F404EBF0414F020414F0414F93020414F410414F0414F60414F0414F04EEF0412F70414F30414F0399F50),
  (6, 6, 0x735140301C02, 84, 0x414F0414F0172F0414F0414F01A3F0414F04C8F0224F0414F7E0414F7C0414F0414F0223F0414F0414F01A1F0414F0414F023EF0444F0414F0139F0414F047AF0209F0414F30001F0414F03FBF018AF0414F30209F0414F0414FE730209F0414F3B0414F3B0414F020414F0414F001DF0414F010414F0414F17080414F4D0414F010414F0414F83010414F0412F70414F30),
  (6, 6, 0x854030180902, 84, 0x414F70224F0414F7E0414F0414F0223F0414F0414F01A1F0444F0414F0139F0414F047AF0209F0414F30001F0414F0414F0107F0414F3B0414F0399F0128F0414F0399F0128F0414F0414FE70399F0224F0414F03AEF013DF0414F0399F0157F0414F0414F0172F30399F0209F0414F020414F010414F0414F17080414F4D0414F010414F0414F83010414F0414F60412F70414F30399F0),
  (7, 7, 0x73514030180902, 106, 0x414F0414F04E3F0414F0414F01A3F0414F04C8F0224F0414F7E0414F7C0414F0414F0223F0414F0414F01A1F0414F0414F023EF0444F0414F0139F0414F047AF0209F0414F30001F0414F03FBF018AF0414F0414F0107F0414F3B0414F0399F0128F0414F0414F0121F0414F0399F013DF0414F0414FE70399F0224F0414F03AEF013DF0414F0399F0157F0414F0414F04E4F30399F0209F0414F020414F0414F001DF0414F010414F0414F17080414F4D0414F010414F0414F83010414F0414F60414F0412F70414F30399F0),
  (7, 7, 0x735140301C0100, 115, 0x414F0414F0172F0414F0414F01A3F0414F04C8F0224F0414F7E0414F7C0414F0414F0223F0414F0414F01A1F0414F0414F023EF0444F0414F0139F0414F047AF0209F0414F30001F0414F03FBF018AF0414F30209F0414F0414FE730209F0414F3B0414F3B0414F500DFF0414F0414F009FF0414F500DAF0414F0414F00DAF75008CF0414F0331F00C0F0414F500DAF0414F0414F008CF3500DAF0414F020414F0414F001DF0414F010414F0414F17080414F4D0414F010414F0414F83010414F0414F04E5F0414F0412F70414F350),
  (7, 7, 0x85403018090100, 115, 0x414F70224F0414F7E0414F0414F0223F0414F0414F01A1F0444F0414F0139F0414F047AF0209F0414F30001F0414F0414F0107F0414F3B0414F0399F0128F0414F0399F0128F0414F0414FE70399F0224F0414F03AEF013DF0414F0399F0157F0414F0414F0172F30399F0209F0414F500DFF0414F500DAF0414F0414F00DAF75008CF0414F0331F00C0F0414F500DAF0414F0414F008CF3500DAF0414F0414F0087F0414F020414F010414F0414F17080414F4D0414F010414F0414F83010414F0414F60414F0414F04E5F0412F70414F30399F50),
  (8, 8, 0x7351403018090100, 140, 0x414F0414F04E3F0414F0414F01A3F0414F04C8F0224F0414F7E0414F7C0414F0414F0223F0414F0414F01A1F0414F0414F023EF0444F0414F0139F0414F047AF0209F0414F30001F0414F03FBF018AF0414F0414F0107F0414F3B0414F0399F0128F0414F0414F0121F0414F0399F013DF0414F0414FE70399F0224F0414F03AEF013DF0414F0399F0157F0414F0414F04E4F30399F0209F0414F500DFF0414F0414F009FF0414F500DAF0414F0414F00DAF75008CF0414F0331F00C0F0414F500DAF0414F0414F008CF3500DAF0414F0414F0087F0414F020414F0414F001DF0414F010414F0414F17080414F4D0414F010414F0414F83010414F0414F60414F0414F04E5F0414F0412F70414F30399F50),
  (5, 5, 0x735140331E, 62, 0x44007AF440128F440224F44E44C40240244023EF408440139F408440209F44D44018AF44D440107F44D44104144403),
  (6, 6, 0x73514033180E, 84, 0x44007AF440128F440224F44E44C40240244023EF406440139F406440209F440001F44018AF440107F44604B4401A5F4401A3F44D440157F44D4410414404E3F44D444040399F),
  (6, 6, 0x735140301E02, 84, 0x3301EFF330128F330224F33E33C330223F33B33023EF330139F330209F330001F33018AF330209F330107F330209F33B330209F30233001DF30833001CF3083404E4F30834130133303FBF30),
  (6, 6, 0x854030180E02, 84, 0x399F70224F0399F7E0399F0399F0223F0399F0399F0128F0444F0399F0139F0399F047AF0209F0399F30001F0399F0399F0107F0399F3B0399F0399F01A3F0399F0399F0128F70399F0157F04C8F0399FE0399F0399F013DF0399F0399F0157F30399F01EFF047AF0399F0209F0399F020399F020399F0399F001CF7060399F4007AF0399F060399F0399F6300209F0399F4103AEF70399F30399F0),
  (7, 7, 0x73514030180E02, 106, 0x399F0399F04E3F0399F0399F0128F0399F04C8F0224F0399F7E0399F7C0399F0399F0223F0399F0399F0128F0399F0399F023EF0444F0399F0139F0399F047AF0209F0399F30001F0399F03FBF018AF0399F0399F0107F0399F3B0399F0399F01A5F0399F0399F01A3F0399F0399F013DF70399F0157F04C8F0399FE0399F0399F013DF0399F0399F0157F30399F04E4F047AF0399F0209F0399F020399F0399F001DF0399F060399F0399F001CF7060399F404E5F0399F060399F0399F6300209F0399F4103AEF0399F70399F30399F0),
  (6, 6, 0x735140311E01, 90, 0x44007AF440128F440224F44E44C40240244023EF408440139F408440209F44D44018AF44D440107F44D4410414400DFF44009FF44008CF44009EF44008CF4404E7F0484400DAF4400DAF444034),
  (7, 7, 0x73514031180E01, 115, 0x44007AF440128F440224F44E44C40240244023EF406440139F406440209F440001F44018AF440107F44604B4401A5F4401A3F44D440157F44D4410414404E3F44D4400DFF44009FF440087F44009EF440087F4404E7F046440087F440209F4400DAF444040399F4),
  (6, 6, 0x735140321E00, 90, 0x331F0331F00F7F0331F0331F0128F0331F0331F0224F0331F0331FE0331F0331FC0331F500DFF0331F500DFF0331F0331F023EF0331F5008CF0331F0331F0139F0331F5008CF0331F0331F0209F0331F0331F00C0F0331F0331F018AF0331F0331F00C0F0331F0331F0107F0331F0331F00C0F0331F0331F00DAF50331F00DAF0331F020331F0331F001DF0331F080331F0331F001CF0331F080331F404E9F5080331F410331F010331F0331F0331F530),
  (7, 7, 0x73514032180E00, 115, 0x331F0331F00F7F0331F0331F0128F0331F0331F0224F0331F0331FE0331F0331FC0331F500DFF0331F500DFF0331F0331F023EF0331F50087F0331F0331F0139F0331F50087F0331F0331F0209F0331F0331F0001F0331F0331F018AF0331F0331F0107F0331F0331F0087F50331FB0331F0331F01A5F0331F0331F01A3F0331F0331F00C0F0331F0331F0157F0331F0331F00C0F0331F0331F00DAF50331F00DAF0331F0331F04E3F0331F0331F00C0F0331F020331F0331F001DF0331F060331F0331F001CF0331F060331F404E9F5060331F0331F60331F00209F0331F410331F0331F0331F50331F0399F0),
  (7, 7, 0x735140301E0100, 115, 0x3301EFF330128F330224F33E33C330223F33B33023EF330139F330209F330001F33018AF330209F330107F330209F33B330209F3500DFF33009FF35008CF33009EF35008CF30331F04E4F35008CF30331F00DAF3500DAF30233001DF30833001CF3083404E6F3083413013304E9F33303FBF350),
  (7, 7, 0x854030180E0100, 115, 0x399F70224F0399F7E0399F0399F0223F0399F0399F0128F0444F0399F0139F0399F047AF0209F0399F30001F0399F0399F0107F0399F3B0399F0399F01A3F0399F0399F0128F70399F0157F04C8F0399FE0399F0399F013DF0399F0399F0157F30399F01EFF047AF0399F0209F0399F500DFF0399F500DFF0399F0399F009EF750087F0399F0331F00F7F0399F50087F0399F0399F0087F350209F0399F0331F00DAF0399F020399F020399F0399F001CF7060399F4007AF0399F060399F0399F6300209F0399F410399F0399F04E9F03AEF70399F30399F50),
  (8, 8, 0x73514030180E0100, 140, 0x399F0399F04E3F0399F0399F0128F0399F04C8F0224F0399F7E0399F7C0399F0399F0223F0399F0399F0128F0399F0399F023EF0444F0399F0139F0399F047AF0209F0399F30001F0399F03FBF018AF0399F0399F0107F0399F3B0399F0399F01A5F0399F0399F01A3F0399F0399F013DF70399F0157F04C8F0399FE0399F0399F013DF0399F0399F0157F30399F04E4F047AF0399F0209F0399F500DFF0399F0399F009FF0399F50087F0399F0399F009EF750087F0399F0331F04E5F0399F50087F0399F0399F0087F350209F0399F0331F00DAF0399F020399F0399F001DF0399F060399F0399F001CF7060399F404E7F0399F060399F0399F6300209F0399F410399F0399F04E9F03AEF0399F70399F30399F50),
  (4, 4, 0x8547300E, 37, 0x200A000223F00200B0001A3F00100100D00D0014000),
  (5, 5, 0x735147300E, 53, 0x4E3F00200200A00C000223F00200023EF00B0001A5F0001A3F00100100D00D00140000),
  (5, 5, 0x854030170E, 56, 0x2009000223F002000139F0090020004E4F00B0001A3F00100100800D00100800140000),
  (6, 6, 0x73514030170E, 75, 0x4E3F00200200900C000223F00200023EF000139F00900200018AF0004E4F00B0001A5F0001A3F00100100800D001008001400000),
  (6, 6, 0x8B854030180E, 81, 0x2006000224F0060020090001A1F006000223F002000139F0060004E4F009002000107F00B0001A3F00100100800D001008001040000),
  (7, 7, 0x8B73514030180E, 100, 0x1A3F0060004E3F002000224F00600200900C0001A1F006000223F00200023EF000139F0060004E4F00900200018AF000107F00B0001A5F0001A3F00100100800D0010080010400000),
  (6, 6, 0x7A7351403818, 81, 0x121F001000174F00200100800200900C00D001000128F00200023EF00600E00600800100900200018AF000107F00600B00414F0000),
  (6, 6, 0x857A40301809, 81, 0x2001002009001008000223F00200D001000139F009002008001000107F00B000128F00200E006000174F006006000209F0412F00000),
  (7, 7, 0x7A735140301809, 100, 0x121F0010004E3F00200100800200900C00D001000223F00200023EF000139F00800100900200018AF000107F00B000128F000121F00600E0060004E4F006006000209F00414F00000),
  (6, 6, 0x73715140380E, 78, 0x2009000174F00200200900C000128F0020001A1F00600023EF00600E0060001A5F0010080001A3F00100100800D001400000),
  (5, 5, 0x857240300E, 50, 0x2009002009000223F002000139F0001A3F00100100800100800D00140000),
  (6, 6, 0x73725140300E, 66, 0x20090004E3F00200200900C000223F00200023EF000139F0001A5F0010080001A3F00100100800D001400000),
  (6, 6, 0x857140300E09, 78, 0x2009002009000223F002000139F0001A3F00100100800100800D001000128F0020004E4F00600E006000174F00600013DF400000),
  (7, 7, 0x73715140300E09, 97, 0x20090004E3F00200200900C000223F00200023EF000139F0001A5F0010080001A3F00100100800D001000128F0004E4F006000121F00600E0060004E6F00600013DF4000000),
  (6, 6, 0x856A40180E09, 78, 0x20001A1F002009009002000107F0001A3F00100100D001008008001000128F0020060001A1F00E006006000209F00013DF400000),
  (7, 7, 0x736A5140180E09, 97, 0x20001A1F0004E3F00200200900C00900200018AF000107F0001A5F00100D0001A3F001001008008001000128F0060001A1F000121F00600E006006000209F00013DF4000000),
  (6, 6, 0x73655138180E, 78, 0x9002000174F002000128F002006000224F00023EF00600900200018AF00600B0001A5F0080010001A3F00100D001008001400000),
  (6, 6, 0x856530180E09, 78, 0x9002000223F00200900200B0001A3F00100800100D001008001000128F002006000224F000174F006006000209F00013DF400000),
  (7, 7, 0x73655130180E09, 97, 0x90020004E3F002000223F00200023EF00900200018AF00B0001A5F0080010001A3F00100D001008001000128F006000224F000121F0060004E4F006006000209F00013DF4000000),
  (6, 6, 0x73504038180E, 78, 0x20001A3F002009000128F0020060001A3F00E006009002000107F00600B0001A5F001000121F00100800D001008001400000),
  (7, 7, 0x73504030180E09, 97, 0x20001A3F002009000223F002000139F009002000107F00B0001A5F001000121F00100800D001008001000128F0060001A3F00E0060004E3F006006000209F00013DF4000000),
  (6, 6, 0x51403818150E, 81, 0x44C44023EF44644E44644018AF440107F44644B4401A3F4024424094464024494024401A3F44144144844D441448441444400414F),
  (7, 7, 0x51403018150E09, 100, 0x44C44023EF440139F44018AF440107F44B4401A3F4024424094401A1F4024494024401A3F44144144844D441448441440121F44644E4464404E3F446446440209F44013DF444400414F4),
  (5, 5, 0x8540301E14, 62, 0x2009000223F002000139F009002000107F000209F00B000209F000128F00200E00800B008008000209F40000),
  (6, 6, 0x735140301E14, 84, 0x4E3F00200200900C000223F00200023EF000139F00900200018AF000209F000107F000209F00B000209F000128F00018AF00800E00800B008008000209F400000),
  (6, 6, 0x8A5140301814, 78, 0x1A3F00200200900C00013DF00200023EF000139F00900200018AF000107F00B000128F0020001A3F00600E0060001A1F006006000209F0414F00000),
  (6, 6, 0x85403018140E, 81, 0x2009000223F002000139F009002000107F00B000128F00200E0060001A1F006006000209F0001A3F002000157F00E00013DF000157F0004E5F000209F400000),
  (7, 7, 0x7351403018140E, 103, 0x4E3F00200200900C000223F00200023EF000139F00900200018AF000107F00B000128F0001A3F00600E0060001A1F006006000209F0004E4F0001A3F00013DF000157F00E00013DF000157F0004E5F000209F4000000),
  (5, 5, 0x8540301C14, 62, 0x2009000223F002000139F00900200E000209F00B00B0001A3F00100100800D00100800140000),
  (6, 6, 0x735140301C14, 84, 0x4E3F00200200900C000223F00200023EF000139F00900200018AF000209F00E000209F00B00B0001A5F0001A3F00100100800D001008001400000),
  (6, 6, 0x795140301814, 78, 0x121F00200200900C00013DF00200023EF000139F00900200018AF000107F00B000128F0010001A3F00100100800D001008001400000),
  (6, 6, 0x854030181409, 81, 0x2009000223F002000139F009002000107F00B0001A3F00100100800D001008001000121F00200E000224F00013DF000157F0004E5F000209F400000),
  (7, 7, 0x73514030181409, 103, 0x4E3F00200200900C000223F00200023EF000139F00900200018AF000107F00B0001A5F0001A3F00100100800D0010080010004E4F000121F00013DF00E000224F00013DF000157F0004E5F000209F4000000),
  (4, 4, 0x8548300F, 37, 0x200A000223F00200B0001A3F00100100D00D0014000),
  (5, 5, 0x735148300F, 53, 0x4E3F00200200A00C000223F00200023EF00B0001A5F0001A3F00100100D00D00140000),
  (5, 5, 0x854030180F, 56, 0x2009000223F002000139F0090020004E4F00B0001A3F00100100800D00100800140000),
  (6, 6, 0x73514030180F, 75, 0x4E3F00200200900C000223F00200023EF000139F00900200018AF0004E4F00B0001A5F0001A3F00100100800D001008001400000),
  (4, 4, 0x8548340E, 40, 0x200A000223F00200600B0001A3F00100100D00D0014000),
  (5, 5, 0x735148340E, 56, 0x4E3F00200200A00C000223F00200023EF00600B0001A5F0001A3F00100100D00D00140000),
  (5, 5, 0x854034180E, 59, 0x2009000223F002000139F0090020004E4F00600B0001A3F00100100800D00100800140000),
  (6, 6, 0x73514034180E, 78, 0x4E3F00200200900C000223F00200023EF000139F00900200018AF0004E4F00600B0001A5F0001A3F00100100800D001008001400000),
  (5, 5, 0x854430180E, 59, 0x2009000223F002000139F009002006000209F00B0001A3F00100100800D00100800140000),
  (6, 6, 0x73514430180E, 78, 0x4E3F00200200900C000223F00200023EF000139F00900200018AF006000209F00B0001A5F0001A3F00100100800D001008001400000),
  (4, 4, 0x8648300E, 37, 0x200A000223F00200B0001A3F00100100D00D0014000),
  (5, 5, 0x735548300E, 56, 0x4E3F00200200A006000209F000223F00200023EF00B0001A5F0001A3F00100100D00D00140000),
  (5, 5, 0x864030180E, 56, 0x2009000223F002000139F0090020004E4F00B0001A3F00100100800D00100800140000),
  (6, 6, 0x73554030180E, 78, 0x4E3F00200200900C000223F00200023EF000139F009002006000209F0004E4F00B0001A5F0001A3F00100100800D001008001400000),
  (5, 5, 0x745148300E, 53, 0x4E6F00200200A00C000223F00200023EF00B0001A5F0001A3F00100100D00D00140000),
  (6, 6, 0x74514030180E, 75, 0x4E5F00200200900C000223F00200023EF000139F00900200018AF0004E3F00B0001A5F0001A3F00100100800D001008001400000),
  (5, 5, 0x8548300E03, 47, 0x200A000223F00200B0001A3F00100100D00D0010004E8F0004EEF0004F2F40000),
  (6, 6, 0x735148300E03, 66, 0x4E3F00200200A00C000223F00200023EF00B0001A5F0001A3F00100100D00D0010004E5F0004E8F0004EEF0004F2F400000),
  (6, 6, 0x854030180E03, 69, 0x2009000223F002000139F0090020004E4F00B0001A3F00100100800D0010080010004E8F0004ECF0004EEF0004F2F400000),
  (7, 7, 0x73514030180E03, 91, 0x4E3F00200200900C000223F00200023EF000139F00900200018AF0004E4F00B0001A5F0001A3F00100100800D0010080010004E6F0004E8F0004ECF0004EEF0004F2F4000000),
  (5, 5, 0x8540381C0E, 65, 0x2009000223F00200E00600900200E000209F00600B0001A3F00100100800D00100800140000),
  (6, 6, 0x735140381C0E, 90, 0x4E3F00200200900C000223F00200023EF00600E00600900200018AF000209F00E000209F00600B0001A5F0001A3F00100100800D001008001400000),
  (6, 6, 0x795140301C0E, 84, 0x108F00200200900C000223F00200023EF000139F00900200018AF000209F00E000209F00B00B0001A5F0001A3F00100100800D001008001400000),
  (6, 6, 0x8540301C0E09, 84, 0x2009000223F002000139F00900200E000209F00B00B0001A3F00100100800D001008001000108F00200E0060004E5F0060004FEF400000),
  (7, 7, 0x735140301C0E09, 109, 0x4E3F00200200900C000223F00200023EF000139F00900200018AF000209F00E000209F00B00B0001A5F0001A3F00100100800D0010080010004E4F000108F00600E0060004E5F0060004FEF4000000),
  (6, 6, 0x73675140180E, 84, 0x2006000174F0020001A3F006002009000224F00600C0090020060001A1F00018AF000107F0001A5F00100D0001A3F001001008008001400000),
  (5, 5, 0x735146381E, 65, 0x174F00200200800C008000128F00200023EF00600B00800900100C001001000209F00600140000),
  (5, 5, 0x8A5140381E, 62, 0x18AF00200200800C00B00200023EF00600E00600800200018AF000209F000107F000209F006000209F30000),
  (6, 6, 0x735140381E0E, 84, 0x174F00200200900C000128F00200023EF00600E00600900200018AF000209F000107F000209F006000209F0004E3F00018AF0080004E4F00800B008400000),
  (5, 5, 0x8A51463818, 62, 0xC00100100900C00E0001BBF00100023EF00600E00600900100018AF000107F000209F00600B70000),
  (6, 6, 0x73514638180E, 84, 0x174F00200200900C00E000128F00200023EF00600E00600900200018AF000107F000209F00600B0004E3F00C0010001BBF0010004E6F001400000),
  (5, 5, 0x7363584018, 62, 0x128F00200023EF00100D00100200900E00600100800900200600B008001000107F40000),
  (5, 5, 0x8558403818, 62, 0x1A3F001002009001008000128F00200D00100E006009002008001000107F00600B40000),
  (6, 6, 0x735851403818, 81, 0x1A5F0010004E3F00200200900100800C000128F00200D0010004E4F00600E00600900200800100018AF000107F00600B400000),
  (5, 5, 0x8A85403818, 62, 0x1A3F001001008000224F00E00D001000223F00600E006008001000209F000001F000107F00600B0414F4000),
  (6, 6, 0x8A7351403818, 81, 0x1A3F0010004E3F0001A3F001008000224F00E00C00D001000223F00600023EF00600E006008001000209F000001F00018AF000107F00600B0414F40000),
  (6, 6, 0x8A514038180E, 81, 0x1A3F00200200900C000128F00200023EF00600E00600900200018AF000107F00600B0001A3F0001A5F0004E9F00E0001A1F0060004EBF000209F0414F00000),
  (5, 5, 0x8151403C0E, 62, 0x108F00200200900C00900200018AF000209F00E000209F00D0010001A3F00100100800800140000),
  (6, 6, 0x7351403C380E, 84, 0x174F00200200900C00900200018AF000209F00E000209F0004E3F002000108F00600E0060001A5F0001A3F00100100800800100D001400000),
  (5, 5, 0x736648380E, 62, 0x200900200A000107F000209F000128F002000107F00600600B0001A5F00100800100D00D00140000),
  (6, 6, 0x73514840380E, 81, 0x174F00200200A00018AF0020090004E3F000128F00200023EF00600600B000107F0060001A5F0001A3F00100100D00100800D001400000),
  (5, 5, 0x735B48380E, 62, 0x900200200A000107F00E000128F0020060001A1F0060001BBF0001A5F00800100100D00D00140000),
  (6, 6, 0x73514838180E, 81, 0x174F00200200A00C000128F00200023EF0060060001BBF0090020004E3F0060001A1F0001A5F0001A3F00100100D00D001008001400000),
  (5, 5, 0x73665B380E, 62, 0x2009009002000107F000209F000128F00200E00600600B0001A5F00100800800100D00140000),
  (6, 6, 0x735B5140380E, 81, 0x900200020CF002002009000107F0004E3F000128F00200600B000108F00600E0060001A5F00800100018AF00100100800D001400000),
  (6, 6, 0x735B4038180E, 81, 0x900200200900C000128F0020060001A1F00E0060090020004E6F00600018AF0001A5F00800100100800D001008001400000),
  (5, 5, 0x73664D180E, 59, 0x200900200900E006009002000107F00600B0001A5F00100800100800800140000),
  (6, 6, 0x73514D40180E, 78, 0x174F00200200900023EF0060020090004E3F00900200018AF00600B000107F0001A5F0001A3F001001008001008008001400000),
  (5, 5, 0x736663180E, 59, 0x2009000128F00200E006009002000107F00600B0001A5F00100800D00100800140000),
  (6, 6, 0x73635140180E, 78, 0x128F00200023EF00200200900E0060004E3F00900200600B000108F000107F0001A5F00D0010004F4F001001008008001400000),
  (6, 6, 0x81514038180E, 81, 0x121F00200200900C00023EF000128F00E000224F00900200018AF000107F0004EFF000209F00D0010001A3F00100100800D001008001400000),
  (6, 6, 0x73665138180E, 81, 0x2009000257F002000128F00200E0060004E5F006009002000107F0004EAF00600B0001A5F00100800C00100D001008001400000),
  (6, 6, 0x73664038180E, 81, 0x2009002009000128F00200023EF0060004E8F00600900200018AF0004EFF00600B0001A5F00100800100800D001008001400000),
  (6, 6, 0x85734038180E, 84, 0x224F00E000224F00E000223F006000223F00600E006000209F000001F000209F000001F000107F00600B0001A3F0010004F5F00100800D001008001440000),
  (6, 6, 0x85514038180E, 81, 0x2009000257F000128F00200023EF00600E00600900200020CF000107F00600B0001A5F0010004F8F00100100800D001008001400000),
  (7, 6, 0x73514038180E, 116, 0x4E3F04E4F0174F0201A3F2020224F209E9004E5F04E6FC004E7F0223F0128F026200121F04E8F023EF001A3F660E04EAFE00224F66090209F9020001F2004ECF04EDF018AF004EFF04F1F0107F0604F3F6001A1F0209FB004F5F04F6F01A5F001A3F04F8F01A3F00121F11004FBF110E88001A1FDD0611004FDF8800209F1140525F00527F0052AF00500F00531F00534F),
  (5, 5, 0x85403B380E, 62, 0x2009009002000139F000128F00200E006006000209F0001A3F00100100800800100D00140000),
  (6, 6, 0x7351403B380E, 84, 0x4E3F00200200900C00900200018AF000139F000128F002000121F00600E006006000209F0001A5F0001A3F00100100800800100D001400000),
  (6, 6, 0x7E514038180E, 87, 0x13AF00200200900C000128F00200023EF00600E00600900200018AF000107F006000209F00D0010001A3F00100100800D001008001400000),
  (6, 6, 0x85403830180E, 81, 0x2009000128F00200E00600013AF002000139F009002000107F006000209F0004E5F0001A3F00100100800D00100D001008001400000),
  (7, 7, 0x7351403830180E, 106, 0x4E3F00200200900C000128F002000121F00600E0060004E4F00200013AF000139F00900200018AF000107F006000209F0004E5F0001A5F0001A3F00100100800D00100D0010080014000000),
  (6, 6, 0x79514038180E, 84, 0x121F00200200900C000128F00200023EF000128F00E0001BBF00900200018AF000107F00B00B00013DF0001A3F00100100800D001008001400000),
  (6, 6, 0x854038180E09, 84, 0x2009000223F00200E0001BBF009002000107F00B00B0001A3F00100100800D001008001000121F00200E000224F00050CF000209F00013DF400000),
  (7, 7, 0x73514038180E09, 109, 0x4E3F00200200900C000223F00200023EF0001A1F00E0001BBF00900200018AF000107F00B00B0001A5F0001A3F00100100800D0010080010004E4F000121F0001A3F00E000224F00050CF000209F00013DF4000000),
  (6, 6, 0x73664530180E, 84, 0x200900200900E006000223F002000139F0004F4F006009002000107F006000209F00B0001A5F00100800100800D001008001400000),
  (6, 6, 0x85454030180E, 81, 0x2009002009000223F002000174F006000139F009002006000209F000107F00B0001A3F00100100800100800D001008001400000),
  (7, 7, 0x7351454030180E, 106, 0x4E3F002002009000121F0060020090004E4F000223F00200023EF0004F5F006000139F00900200018AF006000209F000107F00B0001A5F0001A3F00100100800100800D0010080014000000),
  (6, 6, 0x735857403018, 87, 0x1A5F001000128F00200013DF00100200900100800E006000223F00200D001000506F006000139F009002008001006000209F000107F00B400000),
  (6, 6, 0x73665730180E, 84, 0x2009000128F00200E006000223F002000139F0004F6F006009002000107F006000209F00B0001A5F00100800013DF00100D001008001400000),
  (6, 6, 0x85574030180E, 87, 0x128F00200200900E006000223F00200023EF006000139F009002006000209F000107F00B0001A5F00100013DF00100100800D001008001400000),
  (7, 7, 0x7357514030180E, 106, 0x128F0020004E3F00200200900E0060004E4F000223F0020004F7F00600013AF000139F009002006000209F000108F000107F00B0001A5F00013DF0010004E5F00100100800D0010080014000000),
  (6, 6, 0x8A7951403018, 78, 0x128F0010001A3F001000121F00600100800E00600C00D001000223F00600023EF000139F008001006000001F00018AF000107F00B0414F40000),
  (6, 6, 0x85794030180E, 84, 0x128F006000224F00E00E006000223F000128F000223F006000139F000209F000001F006000001F000107F00B0001A3F00100013DF00100800D001008001440000),
  (7, 7, 0x7973514030180E, 103, 0x121F0060004E3F000128F00E006000224F00E00C000223F006000223F000128F00023EF000139F006000001F000209F000001F00018AF000107F00B00013DF0004E4F0001A3F00100100800D0010080014400000),
  (7, 7, 0x79514030180E09, 103, 0x121F00200200900C000223F00200023EF000139F00900200018AF000107F00B0001A5F0001A3F00100100800D001008001000121F000128F00E000224F0004EFF000128F000516F000209F00052FF4000000),
  (5, 5, 0x8546301E09, 65, 0x2008000223F00200B008009001001000209F00B001000128F00200E008000174F00600600140000),
  (6, 6, 0x735146301E09, 90, 0x4E3F00200200800C008000223F00200023EF00B00800900100C001001000209F00B001000128F000121F00600E008000514F006006001400000),
  (6, 6, 0x8A5140301E09, 84, 0x18AF00200200800C00B00200023EF000139F00800200018AF000209F000107F000209F00B000209F000128F000121F00600E006000514F006006000209F300000),
  (6, 6, 0x8540301E0E09, 84, 0x2009000223F002000139F009002000107F000209F00B000209F00018AF0020004E5F00800B008000128F00200E006000174F006006000209F00053AF400000),
  (7, 7, 0x735140301E0E09, 109, 0x4E3F00200200900C000223F00200023EF000139F00900200018AF000209F000107F000209F00B000209F0004E4F00018AF0080004E5F00800B008000128F000121F00600E006000515F006006000209F00053AF4000000),
  (6, 6, 0x8A5146301809, 84, 0xC00100100900C00E0001BBF00100023EF000139F00E00900100018AF000107F000209F00B000128F000121F00600E006000515F006006000209F700000),
  (6, 6, 0x854630180E09, 84, 0x2009000223F002000139F00E009002000107F000209F00B00C0010001BBF0010004E8F001000128F00200E006000174F006006000209F000157F400000),
  (7, 7, 0x73514630180E09, 109, 0x4E3F00200200900C00E000223F00200023EF000139F00E00900200018AF000107F000209F00B0004E4F00C0010001BBF0010004E8F001000128F000121F00600E006000516F006006000209F000157F4000000),
  (6, 6, 0x736158401809, 84, 0x223F00200023EF00100D001002009000139F00100800900200B008001000107F000128F000516F00600013DF00100E006006000209F400000),
  (6, 6, 0x855840301809, 87, 0x1A3F001002009001008000223F00200D001000139F009002008001000107F00B000128F00200013DF00100E006000516F006006000209F400000),
  (7, 7, 0x73585140301809, 106, 0x1A5F0010004E3F00200200900100800C000223F00200D0010004E4F000139F00900200800100018AF000107F00B000128F00013DF0010004F4F00600E006000516F006006000209F4000000),
  (6, 6, 0x8A8540301809, 84, 0x1A3F001001008000224F00E00D001000223F0001A1F000139F008001000209F000001F000107F00B00013DF000121F00600E006000516F006006000209F0414F40000),
  (7, 7, 0x8A735140301809, 103, 0x1A3F0010004E3F0001A3F001008000224F00E00C00D001000223F0001A1F00023EF000139F008001000209F000001F00018AF000107F00B00013DF0004F2F000121F00600E006000516F006006000209F0414F400000),
  (7, 7, 0x8A514030180E09, 103, 0x1A3F00200200900C0001A1F00200023EF000139F00900200018AF000107F00B0001A3F0001A5F0004EAF00E0001A1F000223F0004EDF000209F000128F000121F00600E006000516F006006000209F000542F0414F000000),
  (5, 5, 0x854C3B0E09, 62, 0x200900900200B000209F0001A3F001001008008001000128F00200E006006000209F00013DF40000),
  (6, 6, 0x73514C3B0E09, 81, 0x4E3F00200200900C00900200018AF00B000209F0001A5F0001A3F001001008008001000128F000121F00600E006006000209F00013DF400000),
  (5, 5, 0x88403B0E09, 59, 0x2009009002000107F00D001001008008001000128F00200E006006000209F00013DF40000),
  (6, 6, 0x7361403B0E09, 81, 0x4E3F00200200900C00900200B000209F000107F0001A5F00D001001008008001000128F000121F00600E006006000209F00013DF400000),
  (6, 6, 0x7E51403B0E09, 84, 0x4E4F00200200900C00900200018AF000107F00D0010001A3F001001008008001000128F002000121F00600E006006000209F00013DF400000),
  (6, 6, 0x85403B300E09, 81, 0x2009009002000107F0004E5F0020004E7F0001A3F00100100800800100D001000128F00200E006006000209F000508F00600013DF400000),
  (7, 7, 0x7351403B300E09, 103, 0x4E3F00200200900C00900200018AF000107F0004E4F0020004E5F0004E7F0001A5F0001A3F00100100800800100D001000128F000121F00600E006006000209F000508F00600013DF4000000),
  (5, 5, 0x85483B0E09, 62, 0x200A00900200B00E0001A3F00100100D008001000128F00200600B0060001A1F00013DF40000),
  (6, 6, 0x7351483B0E09, 81, 0x4E3F00200200A00C00900200023EF00B00E0001A5F0001A3F00100100D008001000128F000121F00600600B0060001A1F00013DF400000),
  (6, 6, 0x735B403B0E09, 81, 0x900200200900C00900200B0001A1F000139F0001A5F008001001008008001000128F00600B00E00600600018AF00013DF400000),
  (6, 6, 0x85403B180E09, 81, 0x2009009002000139F0090020004E5F0001A3F001001008008001008001000128F00200E0060060001A1F00600B00013DF400000),
  (7, 7, 0x7351403B180E09, 103, 0x4E3F00200200900C00900200023EF000139F0090020004E4F0004E5F0001A5F0001A3F001001008008001008001000128F000121F00600E0060060001A1F00600B00013DF4000000),
  (5, 5, 0x854C480E09, 62, 0x200900200A00B00B0001A3F00100100800100D000128F002000107F006006000209F00013DF40000),
  (6, 6, 0x73514C480E09, 81, 0x4E3F00200200900023EF00200A00018AF00B00B0001A5F0001A3F00100100800100D000128F000121F006000107F006006000209F00013DF400000),
  (6, 6, 0x736648300E09, 81, 0x200900200A000107F000209F000223F00200023EF00B0001A5F00100800100D00D001000128F000107F006006000209F000522F00600013DF400000),
  (6, 6, 0x854840300E09, 81, 0x200A002009000223F00200B0004E5F0001A3F00100100D00100800D001000128F002006000209F000107F006000174F00600013DF400000),
  (7, 7, 0x73514840300E09, 103, 0x4E3F00200200A00018AF0020090004E4F000223F00200023EF00B0004E5F0001A5F0001A3F00100100D00100800D001000128F000121F006006000209F000107F006000523F00600013DF4000000),
  (6, 6, 0x735B48300E09, 81, 0x900200200A000107F00E000223F00200023EF000139F0001A5F00800100100D00D001000128F0060001A3F006000224F000523F00600013DF400000),
  (6, 6, 0x854830180E09, 81, 0x200A000223F002000139F0090020004EDF0001A3F00100100D00D001008001000128F002006000224F000174F00600600053DF00013DF400000),
  (7, 7, 0x73514830180E09, 103, 0x4E3F00200200A00C000223F00200023EF000139F0090020004E4F0004EDF0001A5F0001A3F00100100D00D001008001000128F000121F006006000224F000524F00600600053DF00013DF4000000),
  (6, 6, 0x73615B400E09, 81, 0x20CF00200900200B00B002009000139F000107F0001A5F00D001008001001008000128F000108F006006000209F00E00600013DF400000),
  (6, 6, 0x73665B300E09, 81, 0x2009009002000107F000209F000223F002000139F00B0001A5F00100800800100D001000128F00E006006000209F000525F00600013DF400000),
  (7, 7, 0x735B5140300E09, 103, 0x900200020CF002002009000107F0004E3F000223F00200B0004E4F000139F0001A5F00800100018AF00100100800D001000128F006000209F000108F00600E006000525F00600013DF4000000),
  (7, 7, 0x735B4030180E09, 103, 0x900200200900C000223F00200023EF000139F0090020004E8F0004F0F0001A5F00800100100800D001008001000128F0060001A3F00E006000525F00600600018AF00013DF4000000),
  (6, 6, 0x73664C180E09, 81, 0x2009002009000139F0001A1F00900200018AF00B0001A5F001008001008008001000128F000139F006000525F006006000209F00013DF400000),
  (6, 6, 0x854C40180E09, 81, 0x200900200900900200B0004EFF0001A3F001001008001008008001000128F002000174F006000139F006006000209F00013DF400000),
  (7, 7, 0x73514C40180E09, 103, 0x4E3F00200200900023EF0020090004E4F00900200018AF00B0004EFF0001A5F0001A3F001001008001008008001000128F000121F006000526F006000139F006006000209F00013DF4000000),
  (5, 5, 0x884C180E09, 59, 0x2009009002000107F00D001001008008001000139F00200E006006000209F00013DF40000),
  (6, 6, 0x73614C180E09, 81, 0x4E3F002002009000139F00E00900200018AF000107F0001A5F00D001001008008001000128F000139F00600E006006000209F00013DF400000),
  (6, 6, 0x7E514C180E09, 84, 0x4E4F00200200900C00900200018AF000107F00D0010001A3F001001008008001000139F002000121F00600E006006000209F00013DF400000),
  (6, 6, 0x854C30180E09, 81, 0x20090004E5F002009002000107F000500F0001A3F00100100800D001008001000128F00200E006000139F006006000209F00013DF400000),
  (7, 7, 0x73514C30180E09, 103, 0x4E3F00200200900C0004E4F0020004E5F00900200018AF000107F000500F0001A5F0001A3F00100100800D001008001000128F000121F00600E006000139F006006000209F00013DF4000000),
  (6, 6, 0x736661180E09, 81, 0x2009000257F002000139F00E009002000107F00B0001A5F00100800D001008001000128F00E00600052BF006006000209F00013DF400000),
  (7, 7, 0x73615140180E09, 103, 0x223F00200023EF002002009000139F0004E3F00900200B0004EFF000107F0001A5F00D001000509F001001008008001000128F00052BF00600013AF00600E006006000209F00013DF4000000),
  (6, 6, 0x884030180E09, 78, 0x20090004E9F009002000107F000502F00D00100100800D001008001000128F00200E00600013AF006006000209F00013DF400000),
  (7, 7, 0x73614030180E09, 103, 0x4E3F00200200900C00023EF0020004E9F00900200018AF000107F000502F0001A5F00D00100100800D001008001000128F000121F00600E00600013AF006006000209F00013DF4000000),
  (7, 7, 0x7E514030180E09, 106, 0x4E4F00200200900C00023EF0004E9F00900200018AF000107F000502F00D0010001A3F00100100800D001008001000128F002000121F00600E006000525F006006000209F00013DF4000000),
  (7, 7, 0x73665130180E09, 103, 0x2009000257F002000223F002000139F0004E7F009002000107F0004F2F00B0001A5F00100800C00100D001008001000128F00E00600051CF00600052DF006006000209F00013DF4000000),
  (7, 7, 0x73664030180E09, 103, 0x2009002009000223F00200023EF0004F0F00900200018AF0004FAF00B0001A5F00100800100800D001008001000128F000121F006000521F00600052DF006006000209F00013DF4000000),
  (6, 6, 0x4030180E0B09, 84, 0x440139F440107F44B44144844D4414484414424094401A1F40244940244140244E446440174F446446440209F44013DF4460424440412F04),
  (5, 5, 0x8E87403018, 56, 0x128F00100100800E00600D001000223F006000139F008001006000001F000107F00B0414F4000),
  (6, 6, 0x87854030180E, 81, 0xE006000224F00E000223F006000223F000128F000139F006000001F000209F000001F000107F00B00013DF0010004E3F00100100800D001008001440000),
  (6, 6, 0x8E8540301809, 81, 0x1008000224F00E00D001000223F0001A1F000139F008001000209F000001F000107F00B00013DF0010004E4F00600E006000174F006006000209F0414F40000),
  (7, 6, 0x854030180E09, 116, 0x20224F209E9004EBF0223F0223F0201A1F2004EFF04F4F0139F090209F9020001F2004FBF04FEF0107F00503F0508FB001A3F04E3F01A3F021100515F110E88001A1FDD00223F1100518F8800209F1100121F04E4F0128F02620E0525FE00224F6600528F052BF0174F001A1F660054FF6600209F0554F0209F00568F056DF013DF404E6F00576F00579F0057BF00580F00583F),
  (7, 7, 0x85734030180E09, 109, 0x224F00E000224F00E000223F0001A1F000223F0001A1F000139F000209F000001F000209F000001F000107F00B0001A3F001000511F00100800D001008001000121F00600051FF00E006000532F006006000209F00013DF4400000),
  (7, 7, 0x85514030180E09, 106, 0x2009000257F000223F00200023EF000139F00900200020CF000107F00B0001A5F001000514F00100100800D001008001000128F002000523F00600E006000532F006006000209F00013DF4000000),
  (8, 7, 0x73514030180E09, 146, 0x4E3F04E4F04E5F0201A3F2020224F209E9004EAF04EBFC004ECF0223F0223F0201A1F2004EDF04EFF023EF004F1F04F6F0139F090209F9020001F2004F9F04FAF018AF004FDF0500F0107F00505F050AFB00511F0512F01A5F001A3F0514F01A3F00121F1100517F110E88001A1FDD00223F110051AF8800209F110051FF0520F0128F00121F0523F0121F001A3F660E0527FE00224F660052AF052DF0532F001A1F6600551F6600209F0556F0209F0056AF056FF013DF40574F00576F00578F0057BF0057DF00582F00585F),
  (7, 7, 0x73514031180E09, 115, 0x44007AF4400DFF4400DFF440091F44C40240244023EF4001A1F440139F40E440091F4400DFF44018AF440107F44B04B4401A5F4401A3F4400DAF4400DAF44008CF44104144008CF4400DAF440128F440121F440087F44E440087F446046440087F440209F44013DF4440454),
  (7, 7, 0x73514038180E00, 115, 0x550174F5500DFF5500DFF550091F55C550128F5500DFF55023EF550087F55E550087F550091F5500DFF55018AF550107F550087F55B5501A5F5501A3F5500DAF5500DAF55008CF5500C0F5500DAF55008CF5500DAF50255001DF5001A3F55001CF50E546506550001F500209F5410331F555550),
  (7, 7, 0x854030180E0900, 115, 0x5500DFF550091F550223F5500DFF550139F550091F5500DFF550107F55B5501A3F5500DAF5500DAF55008CF5500C0F5500DAF55008CF5500DAF550128F5500DFF55E550087F550174F550087F550087F550209F55013DF50250255001CF50E54007AF5001A1F550001F500209F5415560331F555550),
  (8, 8, 0x73514030180E0900, 140, 0x5504E3F5500DFF5500DFF550091F55C550223F5500DFF55023EF550139F550091F5500DFF55018AF550107F55B5501A5F5501A3F5500DAF5500DAF55008CF5500C0F5500DAF55008CF5500DAF550128F550121F550087F55E550087F5504E4F550087F550087F550209F55013DF50255001DF5001A3F55001CF50E5404E5F5001A1F550001F500209F5415560331F5555550),
  (7, 7, 0x73514032180E09, 115, 0xF7F00200200900C0000DFF00200023EF0001A1F000139F00E00900200018AF000107F00B00B0001A5F0001A3F0010010080000DAF001008001000128F000121F00600E006000087F006006000209F00013DF4000000),
  (7, 7, 0x73514038180E01, 115, 0x174F00200200900C000128F00200023EF00600E00600900200018AF000107F00600B0001A5F0001A3F00100100800D0010080010000DFF00009FF0001A3F00009EF00E000087F006000083F000209F0000DAF4000000),
  (7, 7, 0x854030180E0901, 115, 0x2009000223F002000139F009002000107F00B0001A3F00100100800D001008001000128F00200E006000174F006006000209F00013DF0000DFF00200009EF00E0000F7F0001A1F000083F000209F0000DAF000087F4000000),
  (8, 8, 0x73514030180E0901, 140, 0x4E3F00200200900C000223F00200023EF000139F00900200018AF000107F00B0001A5F0001A3F00100100800D001008001000128F000121F00600E0060004E4F006006000209F00013DF0000DFF00009FF0001A3F00009EF00E0004E5F0001A1F000083F000209F0000DAF000087F40000000),
  (5, 5, 0x5446301F09, 62, 0x431038430002F03133B330002F03A43133E330209F3301A1F336031330107F330128F330040F33B330128F330209F03047AF33),
  (6, 6, 0x5440301F0E09, 84, 0x332039430002F032330139F03A43233E3301A1F4310313304E3F330107F33B330002F3301A5F330209F336032330107F330128F330040F33B330128F330209F33013DF03047AF333),
  (5, 5, 0x5146381F02, 62, 0x33C330139F33023EF33B33B330002F3301A3F33E330209F330128F33B330040F30134130834630130A34133047AF30),
  (6, 6, 0x5140381F0E02, 84, 0x33C33023EF33B330139F33B3301A3F33E330128F33B33018AF33013DF3304E3F330139F33B330002F3301A5F330209F330040F30233230934630230A34234133047AF330),
  (6, 6, 0x5146301F0902, 84, 0x33C330107F33023EF33B330002F3301A3F33E330209F3301A1F330108F330128F330107F330128F3304E4F33B330128F330209F3304E6F301341308340002F30130A34133633047AF330),
  (7, 7, 0x5140301F0E0902, 106, 0x33C33023EF330139F3301A3F33E3301A1F33018AF33020CF3304E3F330107F33B330002F3301A5F330209F330108F330128F330107F330128F3304E4F33B330128F330209F33013DF3304E6F302332309340002F30230A34234133633047AF3330),
  (6, 6, 0x5246301F0901, 90, 0x431038430002F03133B330002F03A43133E330209F3301A1F336031330107F330128F330040F33B330128F330209F3304E8F05130331F00DAF35008CF30331F0084F3500DAF3500ABF30331F00DAF330087F03047AF335),
  (7, 7, 0x5240301F0E0901, 115, 0x332039430002F032330139F03A43233E3301A1F4310313304E3F330107F33B330002F3301A5F330209F336032330107F330128F330040F33B330128F330209F33013DF3304E8F0523300DFF350091F30331F0084F3500DFF3500ABF30331F00DFF30331F00DAF330087F03047AF3335),
  (6, 6, 0x5346301F0900, 90, 0x331F300DAF53008CF0331F30084F5300DAF33B330002F5300ABF0331F300DAF33E330209F3301A1F330087F5300DAF330107F330128F3300BDF33B330128F330209F3304EAF501341308340002F30130A34133653047AF330),
  (7, 7, 0x5340301F0E0900, 115, 0x3300DFF530091F0331F30084F5300DFF330139F5300ABF0331F300DFF33E3301A1F0331F300DAF5300DAF3304E3F330107F33B330002F3301A5F330209F330087F5300DFF330107F330128F3300BDF33B330128F330209F33013DF3304EAF502332309340002F30230A34234133653047AF3330),
  (6, 6, 0x5146381F0100, 90, 0x33C330139F33023EF33B33B330002F3301A3F33E330209F330128F33B3300BDF3500DAF30331F00DAF35008CF30331F0087F3500DAF3500ABF30331F00DAF330040F30134130834630130A3413304EAF33047AF350),
  (7, 7, 0x5140381F0E0100, 115, 0x33C33023EF33B330139F33B3301A3F33E330128F33B33018AF33013DF3304E3F330139F33B330002F3301A5F330209F3300BDF3500DFF3300DFF350091F30331F0087F3500DFF3500ABF30331F00DFF30331F00DAF330040F30233230934630230A3423413304EAF33047AF3350),
  (7, 7, 0x5146301F090100, 115, 0x33C330107F33023EF33B330002F3301A3F33E330209F3301A1F330108F330128F330107F330128F3304E4F33B330128F330209F3304E6F3500DAF30331F00DAF35008CF30331F0084F3500DAF3500ABF30331F00DAF330087F3304E8F301341308340002F30130A3413363304EAF33047AF3350),
  (8, 8, 0x5140301F0E090100, 140, 0x33C33023EF330139F3301A3F33E3301A1F33018AF33020CF3304E3F330107F33B330002F3301A5F330209F330108F330128F330107F330128F3304E4F33B330128F330209F33013DF3304E6F3500DFF3300DFF350091F30331F0084F3500DFF3500ABF30331F00DFF30331F00DAF330087F3304E8F302332309340002F30230A3423413363304EAF33047AF33350),
  (5, 5, 0x8354301F09, 62, 0x301308330139F33B43D031330209F330001F030001F4313301A1F330107F330128F33603133013DF33B330027F330209F30047AF33),
  (6, 6, 0x735440301F09, 84, 0x3023013304E3F330107F3310383301BFF33B43D031330139F330209F330001F030001F43133E3301A1F330128F336031330107F33013DF33013DF33B330027F330209F303047AF33),
  (5, 5, 0x8351302702, 62, 0x33C33E330139F33B33023EF330209F330001F3301A3F330209F33013DF33B301308330027F30134D30130634133047AF30),
  (6, 6, 0x735140302702, 84, 0x33020CF330128F3304E3F33E33C3301BFF33B33023EF330139F330209F330001F3301A3F330209F33E330209F33013DF33B302330027F30133130834D301306341333047AF30),
  (6, 6, 0x8351301F0902, 84, 0x33C330107F330139F33B33023EF330209F330001F3301A3F3301A1F330107F330128F330108F33013DF33013DF33B3304E4F330209F3013083304E6F30134D301300001F34133633047AF330),
  (7, 7, 0x735140301F0902, 106, 0x33020CF33018AF3304E3F330107F33C3301BFF33B33023EF330139F330209F330001F3301A3F33E3301A1F330128F330108F33013DF330107F33013DF33013DF33B3304E4F330209F3023304E6F30133130834D301300001F341336333047AF330),
  (6, 6, 0x8352301F0901, 90, 0x301308330139F33B43D031330209F330001F030001F4313301A1F330107F330128F33603133013DF33B330027F330209F3500DAF35008CF3304E8F05130331F00C0F3500DAF350083F30331F00DAF330087F30047AF335),
  (7, 7, 0x735240301F0901, 115, 0x3023013304E3F330107F3310383301BFF33B43D031330139F330209F330001F030001F43133E3301A1F330128F336031330107F33013DF33013DF33B330027F330209F3500DFF3304E8F0513300DAF35008CF30331F00C0F3500DAF350083F30331F00DAF330087F303047AF335),
  (6, 6, 0x8353301F0900, 90, 0x3500DAF35008CF330139F33B0331F300C0F5300DAF330209F330001F530083F0331F300DAF3301A1F330107F330128F330087F5300DAF33013DF33B3300A4F330209F3013083304EAF50134D301300001F34133635047AF330),
  (7, 7, 0x735340301F0900, 115, 0x3500DFF3500DAF3304E3F330107F3300DAF53008CF3301BFF33B0331F300C0F5300DAF330139F330209F330001F530083F0331F300DAF33E3301A1F330128F330087F5300DAF330107F33013DF33013DF33B3300A4F330209F3023304EAF50133130834D301300001F341336353047AF330),
  (6, 6, 0x835130270100, 90, 0x33C33E330139F33B33023EF330209F330001F3301A3F330209F33013DF33B3500DAF35008CF3300A4F3500DAF30331F00C0F3500DAF350087F30331F00DAF301308330027F30134D3013063413304EAF33047AF350),
  (7, 7, 0x73514030270100, 115, 0x33020CF330128F3304E3F33E33C3301BFF33B33023EF330139F330209F330001F3301A3F330209F33E330209F33013DF33B3500DFF3300A4F3500DAF3300DAF35008CF30331F00C0F3500DAF350087F30331F00DAF302330027F30133130834D3013063413304EAF333047AF350),
  (7, 7, 0x8351301F090100, 115, 0x33C330107F330139F33B33023EF330209F330001F3301A3F3301A1F330107F330128F330108F33013DF33013DF33B3304E4F330209F3500DAF35008CF3304E6F3500DAF30331F00C0F3500DAF350083F30331F00DAF330087F3013083304E8F30134D301300001F3413363304EAF33047AF3350),
  (8, 8, 0x735140301F090100, 140, 0x33020CF33018AF3304E3F330107F33C3301BFF33B33023EF330139F330209F330001F3301A3F33E3301A1F330128F330108F33013DF330107F33013DF33013DF33B3304E4F330209F3500DFF3304E6F3500DAF3300DAF35008CF30331F00C0F3500DAF350083F30331F00DAF330087F3023304E8F30133130834D301300001F3413363304EAF333047AF3350),
  (4, 4, 0x7E514329, 40, 0x33020CF33230230933C30633B33133018AF331031438047AF303),
  (5, 5, 0x7351433029, 62, 0x33020CF33230230933C3063304E3F33233023EF430002F036330209F33133018AF33103143833B331330047AF3),
  (5, 5, 0x7E51431F0E, 62, 0x33020CF33230230933C306330209F3323301A3F030001F43633B33133018AF3314310383304E4F331047AF3033),
  (6, 6, 0x735143301F0E, 84, 0x33020CF33230230933C3063304E3F33233023EF430002F036330209F3323301A3F030001F4363301A1F3301A5F33018AF33143103833B3313304E4F331330047AF33),
  (6, 6, 0x735440301F0E, 84, 0x30230233015CF330107F33C03633004AF33B430002F036330139F330209F330001F030001F43633E3301A1F3301A5F431031330157F330107F33B330002F33002CF330209F303047AF33),
  (5, 5, 0x7E51402902, 62, 0x33020CF33B330139F33B33C33B330001F33018AF330209F33E330209F30230233002CF3063304E7F306301341047AF3330),
  (6, 6, 0x735140302902, 84, 0x33020CF330128F33015CF330107F33C3304E3F33B33023EF330139F330209F330001F33018AF330209F33E330209F33B330209F30233002CF3063304E7F306340002F306301341333047AF30),
  (6, 6, 0x7E51401F0E02, 84, 0x33020CF33B330139F33B33C330209F33B3301A3F33E33B330002F33018AF33013DF330157F330107F3304E4F330209F30230233004AF3063304E7F306300001F346341047AF33330),
  (7, 7, 0x735140301F0E02, 106, 0x33020CF330128F33015CF330107F33C3304E3F33B33023EF330139F330209F330001F3301A3F33E3301A1F3301A5F33018AF33013DF330157F330107F33B330002F3304E4F330209F3023304E6F3063304E7F306340002F306300001F346341333047AF330),
  (6, 6, 0x735341301F0E, 90, 0x3500DFF35230230933C5063300C7F3320331F30084F530087F430002F036330209F332530083F0331F30087F030001F4363301A1F3301A5F0331F300DAF53143103833B3313300A9F331350047AF33),
  (5, 5, 0x7E51412901, 65, 0x33020CF33230230933C30633B33133018AF3310314383500DFF3523300A9F350087F3304ECF0563500DAF30331F1047AF3035),
  (6, 6, 0x735141302901, 90, 0x33020CF33230230933C3063304E3F33233023EF430002F036330209F33133018AF33103143833B3313500DFF3300A9F350087F3304ECF05630331F0084F350087F3500DAF30331F1330047AF35),
  (6, 6, 0x7E51411F0E01, 90, 0x33020CF33230230933C306330209F3323301A3F030001F43633B33133018AF3314310383304E4F3313500DFF3523300C7F350087F3304ECF056350083F30331F0087F30331F00DAF047AF30335),
  (7, 7, 0x735141301F0E01, 115, 0x33020CF33230230933C3063304E3F33233023EF430002F036330209F3323301A3F030001F4363301A1F3301A5F33018AF33143103833B3313304E4F3313500DFF3304E6F350087F3304ECF05630331F0084F350087F350083F30331F0087F30331F00DAF330047AF335),
  (6, 6, 0x735242301F0E, 90, 0x3023023500DFF350091F33C05633004AF3300DFF430002F0360331F30084F530087F330209F3300DFF030001F436530083F0331F30087F3301A1F3301A5F4310310331F300DAF53008CF33B3300DAF33002CF3300DAF305047AF33),
  (7, 7, 0x735240301F0E01, 115, 0x30230233015CF330107F33C03633004AF33B430002F036330139F330209F330001F030001F43633E3301A1F3301A5F431031330157F330107F33B330002F33002CF330209F3500DFF3304EDF0563304E3F350087F30331F0084F350087F350083F30331F0087F30331F00DAF303047AF335),
  (5, 5, 0x7E51422900, 65, 0x33020CF3300DFF3500DFF350091F33C350087F33B3300DAF33018AF3300DAF5300DAF0331F3008CF30230233002CF3063304F2F506301341047AF3530),
  (6, 6, 0x735142302900, 90, 0x33020CF3300DFF3500DFF350091F33C350087F3304E3F3300DFF33023EF0331F30084F530087F330209F3300DAF33018AF3300DAF5300DAF0331F3008CF33B3300DAF30233002CF3063304F2F506340002F306301341335047AF30),
  (6, 6, 0x7E51421F0E00, 90, 0x33020CF3300DFF3500DFF350091F33C350087F330209F3300DFF3301A3F530083F0331F30087F33B3300DAF33018AF3300DAF0331F300DAF53008CF3304E4F3300DAF30230233004AF3063304F2F506300001F346341047AF35330),
  (7, 7, 0x735142301F0E00, 115, 0x33020CF3300DFF3500DFF350091F33C350087F3304E3F3300DFF33023EF0331F30084F530087F330209F3300DFF3301A3F530083F0331F30087F3301A1F3301A5F33018AF3300DAF0331F300DAF53008CF33B3300DAF3304E4F3300DAF3023304E7F3063304F2F506340002F306300001F346341335047AF330),
  (7, 7, 0x735340301F0E00, 115, 0x3500DFF3500DFF33015CF330107F33C530087F3300C7F33B0331F30084F530087F330139F330209F330001F530083F0331F30087F33E3301A1F3301A5F0331F300DAF5300DAF330157F330107F33B330002F3300A9F330209F3023304F2F5063304EDF306340002F306300001F346341353047AF330),
  (6, 6, 0x7E5140290100, 90, 0x33020CF33B330139F33B33C33B330001F33018AF330209F33E330209F3500DFF3500DFF3300A9F350087F3304E7F350087F3500DAF30331F00DAF30230233002CF3063304EDF3063013413304F2F047AF33350),
  (7, 7, 0x73514030290100, 115, 0x33020CF330128F33015CF330107F33C3304E3F33B33023EF330139F330209F330001F33018AF330209F33E330209F33B330209F3500DFF3300A9F350087F3304E7F350087F30331F0084F350087F3500DAF30331F00DAF30233002CF3063304EDF306340002F3063013413304F2F333047AF350),
  (7, 7, 0x7E51401F0E0100, 115, 0x33020CF33B330139F33B33C330209F33B3301A3F33E33B330002F33018AF33013DF330157F330107F3304E4F330209F3500DFF3500DFF3300C7F350087F3304E7F350087F350083F30331F0087F30331F00DAF30230233004AF3063304EDF306300001F3463413304F2F047AF333350),
  (8, 8, 0x735140301F0E0100, 140, 0x33020CF330128F33015CF330107F33C3304E3F33B33023EF330139F330209F330001F3301A3F33E3301A1F3301A5F33018AF33013DF330157F330107F33B330002F3304E4F330209F3500DFF3304E6F350087F3304E7F350087F30331F0084F350087F350083F30331F0087F30331F00DAF3023304EBF3063304EDF306340002F306300001F3463413304F2F333047AF3350),
  (4, 4, 0x8D7E5129, 40, 0x200600C006000257F00200100600A00100C0010400),
  (5, 5, 0x8B7E514029, 62, 0x200600018AF00600020CF0020004E3F00600200900C00100600A00100018AF00100100804000),
  (5, 5, 0x8D73513029, 56, 0xC006000257F00200B0060004E4F00200023EF00100600A00100C00100D00104000),
  (6, 6, 0x8B7351403029, 81, 0x18AF00600020CF0020004E3F00600200900C00B0060004E4F00200023EF000139F00100600A00100018AF00100100800D001040000),
  (5, 5, 0x8D7E511F0E, 56, 0x200600C006000257F002000209F00600A0020001A3F00D00100C0010004E6F00104000),
  (6, 6, 0x8B7E51401F0E, 81, 0x200600018AF00600020CF0020004E3F00600200900C000209F00600A0020001A3F00E00D00100018AF0010010080004E6F001040000),
  (6, 6, 0x8D7351301F0E, 72, 0xC006000257F00200B0060004E4F00200023EF000209F00600A0020001A3F0001A1F0001A5F00C00100D0010004E6F001040000),
  (7, 7, 0x8B735140301F0E, 100, 0x18AF00600020CF0020004E3F00600200900C00B0060004E4F00200023EF000139F000209F00600A0020001A3F00E0001A1F0001A5F00018AF00100100800D0010004E6F0010400000),
  (6, 6, 0x7A7351403027, 81, 0x20CF00100020CF00200100800200900C00D001000141F00200023EF000139F00600100A0020001A3F00600E0060001A1F006030000),
  (6, 6, 0x7A735140381F, 81, 0x20CF00100020CF00200100800200900C00D001000128F00200023EF006000139F006000209F00100A0020001A3F00E0001A1F006030000),
  (6, 6, 0x7E7A51401F09, 81, 0x200100020CF00200020CF00100200900100800C00A002000209F0010001A3F00E000128F002000108F006000107F006000141F006047AF00000),
  (7, 7, 0x7A735140301F09, 100, 0x20CF00100020CF00200100800200900C00D0010004E3F00200023EF000139F000209F00100A0020001A3F00E0001A1F000128F000108F006000107F0060004E4F0060004E5F0060300000),
  (6, 6, 0x73705140380E, 78, 0x200A00020CF00200200900C000128F002006000209F00023EF006000139F0060001A5F001000209F00018AF00100100800D001400000),
  (6, 6, 0x7E7051400E09, 78, 0x200A00020CF00200200900C00D001001000209F00018AF001001008000128F002006000209F000108F006000107F00600013DF400000),
  (7, 7, 0x73705140300E09, 97, 0x200A00020CF00200200900C0004E3F00200023EF000139F0001A5F001000209F00018AF00100100800D001000128F006000209F000108F006000107F0060004E4F00600013DF4000000),
  (6, 6, 0x736A5140270E, 78, 0x200B00020CF00200200900C00A00200600B0001A3F00600E0060001A5F00100D00018AF00100100800013DF001400000),
  (6, 6, 0x736A51402909, 78, 0x200B00020CF00200200900C00A00100100D00018AF001001008000128F00600B000108F006000107F00600013DF001400000),
  (7, 7, 0x736A51401F0E09, 97, 0x200B00020CF00200200900C00A0020001A3F00E0001A5F00100D00018AF0010010080004E3F001000128F00600B000108F006000107F0060004E4F00600013DF4000000),
  (5, 5, 0x735130260E, 59, 0x257F002000141F00200023EF00A0020001A3F0060001A1F0060001A5F00C00100D00100013DF00140000),
  (6, 6, 0x73655130270E, 78, 0x900200020CF002000141F00200023EF00A0020060004E3F0001A3F0060001A1F0060001A5F00800100018AF00100D00100013DF001400000),
  (5, 5, 0x7351371F0E, 59, 0x257F002000128F00200023EF00600A0020001A3F0001A1F0060001A5F00C00100D001000124F00140000),
  (6, 6, 0x736551381F0E, 78, 0x900200020CF002000128F0020060004E3F00023EF00600A0020001A3F0001A1F0060001A5F00800100018AF00100D001000124F001400000),
  (4, 4, 0x7E512908, 40, 0x257F00200A00100C001000128F002000108F00600013DF0014000),
  (5, 5, 0x7351302908, 59, 0x257F0020004E3F00200023EF00A00100C00100D001000128F000108F006000124F00600013DF00140000),
  (5, 5, 0x7E511F0E08, 59, 0x257F00200A0020001A3F00D00100C0010004E4F001000128F002000108F006000141F00600013DF40000),
  (6, 6, 0x7351301F0E08, 78, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F0001A5F00C00100D0010004E4F001000128F000108F0060004E7F0060004E9F00600013DF400000),
  (5, 5, 0x7E65512909, 59, 0x900200020CF00200A00100800100018AF001000128F0020060004E6F000108F00600013DF00140000),
  (6, 6, 0x736551302909, 78, 0x900200020CF0020004E3F00200023EF00A00100800100018AF00100D001000128F0060004E6F000108F006000124F00600013DF001400000),
  (6, 6, 0x7E65511F0E09, 78, 0x900200020CF00200A0020001A3F00D00100800100018AF0010004E4F001000128F0020060004E6F000108F006000141F00600013DF400000),
  (7, 7, 0x736551301F0E09, 97, 0x900200020CF0020004E3F00200023EF00A0020001A3F0001A1F0001A5F00800100018AF00100D0010004E4F001000128F0060004E6F000108F0060004EAF0060004ECF00600013DF4000000),
  (6, 6, 0x73504030270E, 78, 0x200018AF002009000141F002000139F00A00200600018AF00E0060001A1F0060001A5F00100020CF00100800D00100013DF001400000),
  (6, 6, 0x735040381F0E, 78, 0x200018AF002009000128F00200600018AF000139F00600A00200E0001A1F0060001A5F00100020CF00100800D001000124F001400000),
  (5, 5, 0x7E50402909, 59, 0x200018AF00200900A00100100020CF001008000128F00200600018AF000107F00600013DF00140000),
  (6, 6, 0x735040302909, 78, 0x200018AF0020090004E3F002000139F00A00100100020CF00100800D001000128F00600018AF000107F006000124F00600013DF001400000),
  (6, 6, 0x7E50401F0E09, 78, 0x200018AF00200900A00200E00D00100100020CF0010080004E4F001000128F00200600018AF000107F006000141F00600013DF400000),
  (7, 7, 0x735040301F0E09, 97, 0x200018AF0020090004E3F002000139F00A00200E0001A1F0001A5F00100020CF00100800D0010004E4F001000128F00600018AF000107F0060004E6F0060004E7F00600013DF4000000),
  (6, 6, 0x51403027150E, 81, 0x44C44023EF440139F4401A3F44644E4464401A1F44644018AF40244240944B40240A44244018AF44144144844D44144013DF441444403),
  (6, 6, 0x5140381F150E, 81, 0x44C44023EF446440139F4464401A3F44E4401A1F44644018AF40244240944640240A44244018AF44144144844D441440124F441444403),
  (6, 6, 0x514030291509, 81, 0x44C44023EF440139F44018AF44144144844D44144018AF40244240944B402401442440108F446440107F446440124F44644013DF441444304),
  (7, 7, 0x5140301F150E09, 100, 0x44C44023EF440139F4401A3F44E4401A1F44018AF40244240944B40240A44244018AF44144144844D4414404E3F441440108F446440107F4464404E4F4464404E5F44644013DF4444034),
  (5, 5, 0x7E51402914, 62, 0x20CF00200200900C00A00200018AF000209F00E000209F00B00200018AF006000107F00600013DF00640000),
  (6, 6, 0x735140302914, 84, 0x20CF00200200900C0004E3F00200023EF000139F00A00200018AF000209F00E000209F00B000209F000128F00018AF006000107F00600B00600013DF006400000),
  (6, 6, 0x8A5140301F14, 78, 0x18AF00200200900C00B00200023EF000139F00A0020001A3F00E0001A1F000128F00200018AF006000107F00600B0060001A5F006300000),
  (6, 6, 0x735140302C0E, 78, 0x20CF00200200900C000141F00200023EF000139F00A00200018AF00600E00600B0060001A5F00018AF00013DF000157F00E00B000002F400000),
  (6, 6, 0x7E51401F140E, 81, 0x20CF00200200900C00A0020001A3F00E00B00200018AF006000107F006000141F00600B00200018AF00013DF000157F000107F0004E6F000209F400000),
  (7, 7, 0x735140301F140E, 103, 0x20CF00200200900C0004E3F00200023EF000139F00A0020001A3F00E0001A1F000128F00018AF006000107F00600B0060004E4F0060004E5F00018AF00013DF000157F000107F00B000002F0004E6F000209F4000000),
  (5, 5, 0x7E51402714, 62, 0x20CF00200200900C00A0020001A3F000209F00E000209F00D00100018AF00100100800013DF00140000),
  (6, 6, 0x735140302714, 84, 0x20CF00200200900C0004E3F00200023EF000139F00A0020001A3F000209F00E000209F00013DF00B000128F00018AF00100100800D00100013DF001400000),
  (6, 6, 0x795140301F14, 78, 0x20CF00200200900C00013DF00200023EF000139F00A0020001A3F00E0001A1F000128F00100018AF00100100800D001000128F001400000),
  (5, 5, 0x7E51402C09, 56, 0x20CF00200200900C00A00100018AF001001008000128F002000108F00013DF00E00013DF40000),
  (6, 6, 0x735140302C09, 78, 0x20CF00200200900C0004E3F00200023EF000139F00A00100018AF00100100800D001000128F000108F00013DF00E00013DF00013DF00B400000),
  (6, 6, 0x7E51401F1409, 81, 0x20CF00200200900C00A0020001A3F00E00D00100018AF0010010080004E4F00100013DF002000108F00013DF000107F00013DF0004E7F000209F400000),
  (7, 7, 0x735140301F1409, 103, 0x20CF00200200900C0004E3F00200023EF000139F00A0020001A3F00E0001A1F0001A5F00018AF00100100800D0010004E4F0010004E6F000108F00013DF000107F00013DF00013DF00B0004E7F000209F4000000),
  (5, 5, 0x736E51300E, 59, 0x200A000257F00200C006000141F00200B00600023EF0001A5F00100600C00100D00140000),
  (6, 6, 0x736D5140300E, 84, 0x200A00020CF00200018AF0060020090004E3F00600C000141F00200B00600023EF000139F0001A5F00100600018AF00100100800D001400000),
  (6, 6, 0x735140302C27, 81, 0x20CF00200200900C000141F00200023EF000139F00A00100018AF00100100800D00100A0020001A3F00013DF00E00013DF00013DF00B400000),
  (5, 5, 0x8A51463027, 62, 0xC00100100900C00E00B00100023EF00B000002F00A0010001A3F00600E0060001A1F00630000),
  (6, 6, 0x73514630270E, 84, 0x20CF00200200900C00E000141F00200023EF00B000002F00A0020001A3F00600E0060001A1F0060004E3F00C00100B001000157F001400000),
  (5, 5, 0x7361584027, 62, 0x141F00200023EF00100D001002009000139F00100800A0020001A1F00600013DF00100E00640000),
  (5, 5, 0x8558403027, 62, 0x18AF001002009001008000141F00200D001000139F00A00200013DF00100E0060001A1F00640000),
  (6, 6, 0x735851403027, 81, 0x1A5F0010004E3F00200200900100800C000141F00200D0010004E4F000139F00A00200013DF0010001A3F00600E0060001A1F006400000),
  (5, 5, 0x8A83513027, 62, 0x1008000257F00100C00E00D001000139F00B00023EF000209F001000209F0060001A3F0060001A1F00634000),
  (6, 6, 0x8A7351403027, 81, 0x18AF00100020CF00018AF0010080004E3F00E00C00D0010001BFF00B00023EF000139F000209F001000209F0060001A3F00600E0060001A1F006340000),
  (6, 6, 0x8A514030270E, 81, 0x18AF00200200900C00B00200023EF000139F00A0020001A3F00600E0060001A1F00600018AF00020CF0004E9F00E00B000002F0001A5F006300000),
  (6, 6, 0x7351403F300E, 78, 0x20CF00200200900C00A0020001A3F00600E006000223F00200013AF000139F0001A5F00018AF00100100800D00100D001400000),
  (6, 6, 0x7351403F270E, 84, 0x20CF00200200900C00A00200023EF00B00E00B00A002000108F00018AF00E0001A1F0001A5F00018AF00100100800D00100013DF001400000),
  (5, 5, 0x735630270E, 59, 0x257F002000141F002000139F00A00200E0060001A1F0060001A5F00C00100D00100013DF00140000),
  (5, 5, 0x765130270E, 59, 0x257F002000139F00200023EF00A0020001A3F0060001A1F0060001A5F00C00100D00100013DF00140000),
  (6, 6, 0x735130270E06, 72, 0x257F002000141F00200023EF00A0020001A3F0060001A1F0060001A5F00C00100D00100013DF0010004E3F0004E4F000139F000155F400000),
  (5, 5, 0x73664A300E, 59, 0x200900200900E006000141F002000139F0001A1F0060001A5F00100800100800D00140000),
  (6, 6, 0x73514A40300E, 78, 0x20CF0020020090001A3F0060020090004E3F000141F00200023EF0001A1F006000139F0001A5F00018AF00100100800100800D001400000),
  (5, 5, 0x73665E300E, 59, 0x200900A00200E006000141F002000139F0001A1F0060001A5F00100800013DF00100D00140000),
  (5, 5, 0x855E40300E, 62, 0xA00200200900E00600013AF0020001A1F006000139F0001A3F00100013DF00100100800D00140000),
  (6, 6, 0x735E5140300E, 78, 0xA0020004E3F00200200900E0060004E4F000141F0020001A1F00600013AF000139F0001A5F00013DF0010001A3F00100100800D001400000),
  (5, 5, 0x73664C270E, 62, 0x2009002009000139F00B00A002000139F0060001A1F0060001A5F00100800100800013DF00140000),
  (6, 6, 0x73514C40270E, 81, 0x20CF00200200900023EF0020090004E3F00A0020001A3F0060001A1F006000139F0060001A5F00018AF00100100800100800013DF001400000),
  (5, 5, 0x73614C270E, 62, 0x20CF002002009000139F00E00A002000139F00600E0060001A5F00D00100100800013DF00140000),
  (5, 5, 0x7E514C270E, 62, 0x20CF00200200900C00A0020001A3F00600E00600D00100018AF00100100800013DF00140000),
  (6, 6, 0x73514C30270E, 81, 0x20CF00200200900C0004E3F0020004E4F00A0020001A3F00600E006000139F0060001A5F00018AF00100100800D00100013DF001400000),
  (5, 5, 0x736661270E, 62, 0x2009000257F002000139F00B00A00200E0060001A1F0060001A5F00100800D00100013DF00140000),
  (6, 6, 0x73615140270E, 81, 0x141F00200023EF002002009000139F0004E3F00A0020001A1F00600013AF00600E0060001A5F00D0010004F8F00100100800013DF001400000),
  (6, 6, 0x73614030270E, 81, 0x20CF00200200900C00023EF0020004E7F00A0020001A3F00600E00600013AF0060001A5F00D00100100800D00100013DF001400000),
  (5, 5, 0x837E51270E, 65, 0x200B00C00E000257F002000209F006000209F0020001A3F00600100800D00100018AF00100013DF00144000),
  (6, 6, 0x7E735140270E, 84, 0x20CF00B00020CF00018AF000139F00B0004E3F00E00C000209F006000209F0060001A3F00600E00600D0010001BFF00018AF00100100800013DF001440000),
  (6, 6, 0x7E514030270E, 81, 0x20CF00200200900C00023EF0004E9F00A0020001A3F00600E006000223F00600D00100018AF00100100800D00100013DF001400000),
  (6, 6, 0x73665130270E, 81, 0x2009000257F002000141F002000139F0004E8F00A00200E0060004F0F0060001A1F0060001A5F00100800C00100D00100013DF001400000),
  (6, 6, 0x73664030270E, 81, 0x2009002009000141F00200023EF0004EEF00A0020001A3F0060004F3F0060001A1F0060001A5F00100800100800D00100013DF001400000),
  (6, 6, 0x83735130270E, 84, 0xC00E000257F002000139F00B0004E7F00200023EF000209F006000209F0020001A3F0060001A1F0060010080004FCF00018AF00100D00100013DF001440000),
  (6, 6, 0x85514030270E, 81, 0x2009000257F000141F00200023EF000139F00A0020004F2F00600E0060001A1F0060001A5F0010004FFF00100100800D00100013DF001400000),
  (7, 6, 0x73514030270E, 116, 0x4E3F020CF020CF02018AF20204E4F209E9004E5F04E6FC004E7F04E8F0141F02B2004EAF04EBF023EF004EDF04F0F0139F0A0209FA026200108F04F2F01A3F0018AF660E04F5FE004F7F66004FAF04FBF01A1F0B66004FCF04FDF01A5F0018AF04FFF018AF0020CF1100502F110E880BDD00002F1100510F0504F013DF061140517F0051DF00528F0052CF00505F00533F),
  (5, 5, 0x7E51402927, 62, 0x20CF00200200900C00A00100018AF00100100800A0020001A3F006000107F00600013DF00140000),
  (6, 6, 0x735140302927, 87, 0x20CF00200200900C0004E3F00200023EF000139F00A00100018AF00100100800D00100A0020001A3F006000107F0060001A1F00600013DF001400000),
  (6, 6, 0x7351403D270E, 84, 0x20CF00200200900C00A00200023EF00E00A002000108F006000107F0060001A1F0060001A5F00018AF00100100800D00100013DF001400000),
  (6, 6, 0x7351403F1F0E, 78, 0x20CF00200200900C00A00200023EF006000139F00600A002000121F00E0001A5F00018AF00100100800D0010001A1F001400000),
  (6, 6, 0x7E5140271F0E, 81, 0x20CF00200200900C00A002000108F006000107F00600A002000121F00E00D00100018AF00100100800013DF0010004E6F001400000),
  (7, 7, 0x73514030271F0E, 106, 0x20CF00200200900C0004E3F00200023EF000139F00A002000108F006000107F0060004E4F00600A002000121F00E0004E5F0001A5F00018AF00100100800D00100013DF0010004E6F0014000000),
  (6, 6, 0x73514038270E, 90, 0x20CF00200200900C000128F00200023EF00B00E00B00A0020001A3F000209F00E000209F0001A1F00B0001A5F00018AF00100100800D00100013DF001400000),
  (6, 6, 0x7E5140270E09, 84, 0x20CF00200200900C00A0020001A3F000209F00E000209F00D00100018AF001001008000512F001000128F002000108F00018AF00E000141F000515F400000),
  (7, 7, 0x73514030270E09, 109, 0x20CF00200200900C0004E3F00200023EF000139F00A0020001A3F000209F00E000209F0001A1F00B0001A5F00018AF00100100800D001000512F001000128F000108F00018AF00E000500F0004E4F00B000515F4000000),
  (5, 5, 0x7368511F0E, 59, 0x2006000257F00200C00600A002000209F0060001A3F0001A5F00100D00C001000124F00140000),
  (6, 6, 0x736751401F0E, 84, 0x200600020CF00200018AF0060020090004E3F00600C00A002000209F0060001A3F00E0001A5F00100D00018AF001001008000124F001400000),
  (5, 5, 0x7351493829, 62, 0x20CF00200200900C000128F00200023EF006000139F00600A00100018AF00100100800D00140000),
  (6, 6, 0x73514038291F, 81, 0x20CF00200200900C000128F00200023EF006000139F00600A00100018AF00100100800D00100A0020001A3F0004E3F0001A1F006400000),
  (5, 5, 0x7351463829, 65, 0x20CF00200200900C000139F000128F00200023EF00600B00600A00100C001001000209F00B00140000),
  (6, 6, 0x73514038290E, 84, 0x20CF00200200900C000128F00200023EF006000139F00600A00200018AF000209F00E000209F00B0060001A5F00018AF00020CF0004E3F000139F00B006400000),
  (5, 5, 0x8A5146381F, 62, 0xC00100100900C000139F00B00100023EF00600B00600A0010001A3F00E000209F0001A1F00630000),
  (6, 6, 0x735146381F0E, 84, 0x20CF00200200900C000139F000128F00200023EF00600B00600A0020001A3F00E000209F0001A1F0060004E3F00C00100B0010004E5F001400000),
  (5, 5, 0x736358401F, 62, 0x128F00200023EF00100D001002009000139F00600100800A0020001A1F006000121F00100E40000),
  (5, 5, 0x855840381F, 62, 0x18AF001002009001008000128F00200D001000139F00600A002000124F00100E0001A1F00640000),
  (6, 6, 0x73585140381F, 81, 0x1A5F0010004E3F00200200900100800C000128F00200D0010004E4F006000139F00600A002000124F0010001A3F00E0001A1F006400000),
  (5, 5, 0x8A8351381F, 62, 0x1008000257F00100C000139F00D001000139F00600023EF006000209F001000209F000001F0001A3F0001A1F00634000),
  (6, 6, 0x8A735140381F, 81, 0x18AF00100020CF00018AF0010080004E3F000139F00C00D0010001BFF00600023EF006000139F006000209F001000209F000001F0001A3F00E0001A1F006340000),
  (6, 6, 0x8A5140381F0E, 81, 0x18AF00200200900C00B00200023EF006000139F00600A0020001A3F00E0001A1F00600018AF00020CF0004E9F000139F00B0060001A5F000209F300000),
  (6, 6, 0x7351403F380E, 84, 0x20CF00200200900C00A0020001A3F000209F00E000209F000128F002000108F00018AF00E0001A1F0001A5F00018AF00100100800D00100D001400000),
  (5, 5, 0x736649380E, 62, 0x200900200900E000209F000128F00200E0060001A1F0060001A5F00100800100800D00140000),
  (6, 6, 0x73514940380E, 81, 0x20CF0020020090001A3F0020090004E3F000128F00200023EF0060001A1F00600E0060001A5F00018AF00100100800100800D001400000),
  (5, 5, 0x735C49380E, 62, 0xA00200200900E000139F000128F00200E006000139F0060001A5F00018AF00100100800D00140000),
  (6, 6, 0x735149381F0E, 81, 0x20CF00200200900C000128F00200023EF006000139F00600A0020004E3F00E0060001A5F00018AF00100100800D0010004F2F001400000),
  (5, 5, 0x73665C380E, 62, 0x200900A00200E000209F000128F002000139F0060001A1F0060001A5F00100800C00100D00140000),
  (5, 5, 0x855C40380E, 62, 0xA00200200900E000128F0020001A1F006000139F0060001A3F001000124F00100100800D00140000),
  (6, 6, 0x735C5140380E, 81, 0xA0020004E3F00200200900E0004E4F000128F0020001A1F006000121F006000139F0060001A5F000124F0010001A3F00100100800D001400000),
  (6, 6, 0x735C40381F0E, 81, 0xA00200200900C000128F00200023EF006000139F00600A0020004E7F000121F0060001A5F00018AF00100100800D0010001A3F001400000),
  (5, 5, 0x7351381F11, 59, 0x257F002000128F00200023EF00600A0020001A3F0001A1F0060001A5F00C00100D00100E00140000),
  (5, 5, 0x7356381F0E, 59, 0x257F002000128F002000139F00600A00200E0001A1F0060001A5F00C00100D001000124F00140000),
  (6, 6, 0x7351381F0E06, 72, 0x257F002000128F00200023EF00600A0020001A3F0001A1F0060001A5F00C00100D001000124F00100015BF0004E3F00E0004E4F400000),
  (5, 5, 0x73664D1F0E, 59, 0x2009002009000139F00600A00200E0001A1F0060001A5F001008001008000124F00140000),
  (6, 6, 0x73514D401F0E, 78, 0x20CF00200200900023EF0060020090004E3F00A0020001A3F0001A1F00600E0001A5F00018AF001001008001008000124F001400000),
  (5, 5, 0x7366631F0E, 59, 0x2009000128F002000139F00600A00200E0001A1F0060001A5F00100800D001000124F00140000),
  (6, 6, 0x736351401F0E, 78, 0x128F00200023EF002002009000139F0060004E3F00A0020001A1F006000121F00E0001A5F00D0010004F7F001001008000124F001400000),
  (6, 6, 0x817351401F0E, 78, 0x20CF00600020CF000128F000139F00600015CF000139F00C000209F006000209F000001F0001A3F00E00D0010001BFF00018AF001001008000124F001440000),
  (6, 6, 0x815140381F0E, 81, 0x20CF00200200900C00023EF000128F000139F000128F00A0020001A3F00E000128F000209F00D00100018AF00100100800D001000124F001400000),
  (6, 6, 0x736651381F0E, 81, 0x2009000257F002000128F002000139F0060004E6F00600A00200E0004EFF0001A1F0060001A5F00100800C00100D001000124F001400000),
  (6, 6, 0x736640381F0E, 81, 0x2009002009000128F00200023EF0060004E9F00600A0020001A3F0004F4F0001A1F0060001A5F00100800100800D001000124F001400000),
  (6, 6, 0x837351381F0E, 84, 0xC000139F000257F002000139F00600015CF00200023EF006000209F000001F000209F0020001A3F0001A1F0060010080004F9F00018AF00100D001000124F001440000),
  (6, 6, 0x855140381F0E, 81, 0x2009000257F000128F00200023EF006000139F00600A0020004F1F00E0001A1F0060001A5F0010004FCF00100100800D001000124F001400000),
  (7, 6, 0x735140381F0E, 116, 0x4E3F020CF020CF02018AF20204E4F2090139F9004E5F04E6FC004E7F04E8F0128F026200108F04E9F023EF0018AF6600139F04EBF0139F004EDF660A0209FA020001F2004F0F04F1F01A3F004F4F04F6FE0050CF04F8F01A1F060209F6004F9F04FAF01A5F0018AF04FCF018AF0020CF11004FFF1100139F880BDD061100501F0503F0124F00209F1140544F0054AF00554F00505F0055DF00560F),
  (5, 5, 0x7E51403829, 62, 0x20CF00200200900C000128F00200023EF006000107F00600A00100018AF00100100800D00140000),
  (6, 6, 0x735140383029, 81, 0x20CF00200200900C000128F002000108F006000107F0060004E3F00200013AF000139F00A00100018AF00100100800D00100D001400000),
  (6, 6, 0x7351403D380E, 84, 0x20CF00200200900C00A0020001A3F00E000128F002000108F006000107F0060001A1F0060001A5F00018AF00100100800D00100D001400000),
  (6, 6, 0x7E5140381F0E, 87, 0x20CF00200200900C000128F00200023EF006000107F00600A0020001A3F00E000223F00600D00100018AF00100100800D0010004E5F001400000),
  (7, 7, 0x73514038301F0E, 106, 0x20CF00200200900C000128F002000108F006000107F0060004E3F00200013AF000139F00A0020001A3F00E00052EF0060004E4F0001A5F00018AF00100100800D00100D0010004E5F0014000000),
  (5, 5, 0x7951403829, 62, 0x20CF00200200900C000128F00200023EF00B000139F00B00A00100018AF00100100800D00140000),
  (6, 6, 0x795140381F0E, 84, 0x20CF00200200900C000128F00200023EF00B000139F00B00A0020001A3F00E000128F00B00013DF00018AF00100100800D0010004E3F001400000),
  (5, 5, 0x8151402909, 56, 0x20CF00200200900C00A00100018AF001001008000108F000128F000139F000128F000128F00140000),
  (6, 6, 0x735140382909, 84, 0x20CF00200200900C0004E3F00200023EF00B000139F00B00A00100018AF00100100800D0010004E5F000108F00018AF000139F000124F00013DF001400000),
  (6, 6, 0x8151401F0E09, 78, 0x20CF00200200900C00A0020001A3F00E00D00100018AF0010010080004E4F001000108F000128F000139F000128F000128F000209F00013DF400000),
  (7, 7, 0x735140381F0E09, 109, 0x20CF00200200900C0004E3F00200023EF00B000139F00B00A0020001A3F00E0001A1F00B0001A5F00018AF00100100800D0010004E4F0010004E6F000108F00018AF000139F0004F8F000514F000209F00013DF4000000),
  (5, 5, 0x7E511F1109, 62, 0x257F00200A0020001A3F00D00100C00100E001000128F002000108F006000141F006000107F00140000),
  (6, 6, 0x7351301F1109, 81, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F0001A5F00C00100D00100E001000128F000108F0060004FCF006000155F006000107F001400000),
  (4, 4, 0x7E562909, 40, 0x139F00200A00100E001000128F002000107F00600013DF0014000),
  (5, 5, 0x7356302909, 59, 0x257F0020004E3F002000139F00A00100E00100D001000128F000107F006000124F00600013DF00140000),
  (5, 5, 0x7E561F0E09, 59, 0x139F00200A00200E00D00100C0010004E4F001000128F002000107F006000141F00600013DF40000),
  (6, 6, 0x7356301F0E09, 78, 0x257F0020004E3F002000139F00A00200E0001A1F0001A5F00C00100D0010004E4F001000128F000107F0060004FFF006000538F00600013DF400000),
  (5, 5, 0x7651302909, 62, 0x257F002000139F00200023EF00A00100C00100D001000107F002000108F006000124F00600013DF00140000),
  (6, 6, 0x7651301F0E09, 81, 0x257F002000139F00200023EF00A0020001A3F0001A1F0001A5F00C00100D0010004E3F001000107F002000108F00600015BF006000539F00600013DF400000),
  (5, 5, 0x7E51290906, 50, 0x257F00200A00100C001000128F002000108F00600013DF001000139F0004E8F00E40000),
  (6, 6, 0x735130290906, 72, 0x257F0020004E3F00200023EF00A00100C00100D001000128F000108F006000124F00600013DF0010004E5F0004E8F000139F00E400000),
  (6, 6, 0x7E511F0E0906, 72, 0x257F00200A0020001A3F00D00100C0010004E4F001000128F002000108F006000141F00600013DF000139F0004E8F00E0004ECF400000),
  (7, 7, 0x7351301F0E0906, 94, 0x257F0020004E3F00200023EF00A0020001A3F0001A1F0001A5F00C00100D0010004E4F001000128F000108F006000504F00600053CF00600013DF0004E6F0004E8F000139F00E0004ECF4000000),
  (4, 4, 0x7E664529, 40, 0x2009002009000107F00600A0010010080010084000),
  (5, 5, 0x7E51454029, 56, 0x20CF002002009000108F0060020090004E3F00A00100018AF00100100800100840000),
  (5, 5, 0x7366453029, 62, 0x2009002009000107F0060004E4F002000139F000124F00600A00100100800100800D00140000),
  (6, 6, 0x735145403029, 81, 0x20CF002002009000108F0060020090004E3F0004E4F00200023EF000124F006000139F00A00100018AF00100100800100800D001400000),
  (5, 5, 0x7E66451F0E, 62, 0x2009002009000107F00600A00200E000141F00600D0010010080010080004E6F00140000),
  (6, 6, 0x7E5145401F0E, 81, 0x20CF002002009000108F0060020090004E3F00A0020001A3F000141F00600E00D00100018AF0010010080010080004E6F001400000),
  (6, 6, 0x736645301F0E, 84, 0x2009002009000107F0060004E4F002000139F00050AF00600A00200E000542F0060001A1F0001A5F00100800100800D0010004E6F001400000),
  (7, 7, 0x73514540301F0E, 106, 0x20CF002002009000108F0060020090004E3F0004E4F00200023EF00050AF006000139F00A0020001A3F000542F00600E0001A1F0001A5F00018AF00100100800100800D0010004E6F0014000000),
  (4, 4, 0x7E665729, 40, 0x2009000128F002000107F00600A00100100800013DF0014000),
  (5, 5, 0x7E57514029, 56, 0x128F00200013AF002002009000107F0060004E3F00A00100013DF001000121F00100100840000),
  (5, 5, 0x7366573029, 62, 0x2009000128F002000107F0060004E4F002000139F000124F00600A00100100800013DF00100D00140000),
  (5, 5, 0x8557403029, 62, 0x128F002002009000107F00600013AF00200023EF006000139F00A00100013DF00100100800D00140000),
  (6, 6, 0x735751403029, 81, 0x128F0020004E3F002002009000107F0060004E4F0004E5F002000124F00600013AF000139F00A00100013DF001000121F00100100800D001400000),
  (5, 5, 0x7E5857401F, 62, 0xD001000128F00200013DF001002009001008000107F00600A002000121F0010001A3F00600E40000),
  (6, 6, 0x73585740301F, 87, 0x1A5F001000128F00200013DF001002009001008000107F0060004E3F00200D001000524F006000139F00A002000121F0010001A3F00600E0001A1F400000),
  (5, 5, 0x7E66571F0E, 62, 0x2009000128F002000107F00600A00200E000141F00600D00100100800013DF0010004E9F00140000),
  (6, 6, 0x7E5751401F0E, 81, 0x128F00200013AF002002009000107F0060004E3F00A002000141F006000121F00E00D00100013DF0010004E5F0010010080004E9F001400000),
  (6, 6, 0x736657301F0E, 84, 0x2009000128F002000107F0060004E4F002000139F000513F00600A00200E00054BF0060001A1F0001A5F00100800013DF00100D0010004E9F001400000),
  (6, 6, 0x855740301F0E, 87, 0x128F002002009000107F00600013AF00200023EF006000139F00A00200054BF00600E0001A1F0001A5F00100013DF00100100800D0010004E9F001400000),
  (7, 7, 0x73575140301F0E, 106, 0x128F0020004E3F002002009000107F0060004E4F0004E5F002000514F00600013AF000139F00A00200054BF006000121F00E0001A1F0001A5F00013DF0010004E7F00100100800D0010004E9F0014000000),
  (5, 5, 0x7E79514029, 62, 0x128F00600020CF00B00020CF006000139F00B000107F00600C00D001000209F00100018AF00100100844000),
  (6, 6, 0x797351403029, 81, 0x20CF00600020CF000128F000107F00600015CF000107F00C000124F0060004E3F00B00023EF000139F000209F001000209F00100018AF00100100800D001440000),
  (6, 6, 0x8A795140301F, 78, 0x128F00100018AF00100020CF006001008000107F00600C00D0010001BFF00600023EF000139F000209F001000209F0060001A3F00E0001A1F340000),
  (6, 6, 0x7E7951401F0E, 84, 0x128F00600020CF00B00020CF006000139F00B000107F00600C000209F00B000209F0060001A3F00E00D00100013DF00018AF0010010080004E5F001440000),
  (7, 7, 0x79735140301F0E, 103, 0x20CF00600020CF000128F000107F00600015CF000107F00C000518F0060004E3F00B00023EF000139F000209F006000209F000001F0001A3F00E0001A1F00013DF0004E4F00018AF00100100800D0010004E5F0014400000),
  (6, 6, 0x795140302909, 81, 0x20CF00200200900C00050BF00200023EF000139F00A00100018AF00100100800D001000108F000128F000107F000128F00050DF00B000128F001400000),
  (7, 7, 0x795140301F0E09, 103, 0x20CF00200200900C00050AF00200023EF000139F00A0020001A3F00E0001A1F0001A5F00018AF00100100800D0010004E3F001000108F000128F000107F000128F00050DF00B000128F000209F00056BF4000000),
  (5, 5, 0x7E6C514009, 62, 0x200100020CF00200020CF00100200900100800C000128F002006001000108F006000107F00603FBF0000),
  (6, 6, 0x736C51403009, 84, 0x200100020CF00200020CF00100200900100800C0004E3F00200D00100023EF000139F000128F006001000108F006000107F006000124F006300000),
  (5, 5, 0x7E51402C29, 56, 0x20CF00200200900C00A00200018AF006000107F00600A00200018AF00013DF00E00E40000),
  (6, 6, 0x735140302C29, 81, 0x20CF00200200900C0004E3F00200023EF000139F00A00200018AF006000107F00600B00600A00200018AF00013DF00E00E00B000002F400000),
  (5, 5, 0x7E514B2909, 59, 0x20CF00200200900C000107F00A00100C001000128F002000108F006000107F00600E00140000),
  (6, 6, 0x73514B302909, 84, 0x20CF00200200900C000107F0004E3F00200023EF00B000002F00A00100C00100B001000128F000108F006000107F006000124F00600E001400000),
  (4, 4, 0x885F4009, 40, 0xA001002009001008000128F00200013DF001000107F0064000),
  (5, 5, 0x73615F4009, 59, 0x4E3F00200A00100D001002009000139F001008000128F000121F00600013DF001000107F00640000),
  (5, 5, 0x7E5F514009, 56, 0xA0010004E4F00200200900100800C000128F00200013DF001000121F006000107F00640000),
  (5, 5, 0x855F403009, 62, 0xA0010020090010080004E5F00200D001000139F000128F00200013DF001000107F006000124F00640000),
  (6, 6, 0x735F51403009, 78, 0xA0010004E3F00200200900100800C0004E4F00200D0010004E5F000139F000128F00013DF001000121F006000107F006000124F006400000),
  (5, 5, 0x73664C2909, 62, 0x2009002009000139F00B00A001001008001008000128F000139F006000124F00600013DF00140000),
  (6, 6, 0x73514C402909, 81, 0x20CF00200200900023EF0020090004E3F00A00100018AF001001008001008000128F000108F006000124F006000139F00600013DF001400000),
  (5, 5, 0x73614C2909, 62, 0x20CF002002009000139F000107F00A00100D001001008000128F000139F006000107F00600013DF00140000),
  (5, 5, 0x7E514C2909, 62, 0x20CF00200200900C00A00100018AF001001008000139F002000108F006000107F00600013DF00140000),
  (6, 6, 0x73514C302909, 81, 0x20CF00200200900C0004E3F0020004E4F00A00100018AF00100100800D001000128F000108F006000107F006000139F00600013DF001400000),
  (5, 5, 0x7366612909, 62, 0x2009000257F002000139F00B00A00100100800D001000128F000107F006000124F00600013DF00140000),
  (5, 5, 0x8851402909, 56, 0x2009000257F00A0010004EDF001001008000128F00200013AF006000107F00600013DF00140000),
  (6, 6, 0x736151402909, 81, 0x4E3F00200023EF002002009000139F0004E4F00A00100D0010004EDF001001008000128F000124F00600013AF006000107F00600013DF001400000),
  (6, 6, 0x736140302909, 81, 0x20CF00200200900C00023EF0020004E8F00A00100D00100100800D001000128F000108F006000107F00600013AF00600013DF001400000),
  (5, 5, 0x5140290D09, 62, 0x44C44018AF44144144844018AF402442409401442440108F446440107F44644013DF4414460424403FBF04),
  (5, 5, 0x817E514029, 56, 0x20CF00600020CF000128F000107F006000139F000139F00C00D00100D00100018AF00100100844000),
  (5, 5, 0x7E66512909, 59, 0x2009000257F00200A00100100800C001000128F002000107F00600050BF00600013DF00140000),
  (5, 5, 0x7E66402909, 59, 0x200900200900A001001008001008000128F002000108F006000514F00600013DF00140000),
  (5, 5, 0x847E512909, 59, 0xC000107F000257F00200100800D00100018AF001000107F006000139F002000108F00600013DF00144000),
  (6, 5, 0x7E51402909, 86, 0x4EAF020CF020CF02018AF20204E3F2090107F9004E4F04E5FC0ADA02110018AF04F3F018AF0020CF11004F7F1100107F8800526F04E6F0128F026200108F050DF0108F0018AF6600107F0515F0107F0051AF6600584F04F9F013DF0161404E7F00595F0059BF004FBF005B4F),
  (5, 5, 0x837E512909, 65, 0x200B00C000107F000257F00200100800D00100018AF001000107F00600015CF002000108F00600013DF00144000),
  (6, 6, 0x7E7351402909, 84, 0x20CF00B00020CF00018AF000139F00B0004E3F000107F00C00D001000209F00100018AF001001008000124F006000504F000108F006000107F00600013DF001440000),
  (6, 6, 0x7E5140302909, 81, 0x20CF00200200900C00023EF0004F0F00A00100018AF00100100800D001000128F002000108F006000107F006000530F00600013DF001400000),
  (6, 6, 0x736651302909, 81, 0x2009000257F0020004E9F002000139F0004EFF00A00100100800C00100D001000128F000107F006000510F006000124F00600013DF001400000),
  (6, 6, 0x736640302909, 81, 0x20090020090004E9F00200023EF0004F5F00A00100100800100800D001000128F000108F006000519F006000124F00600013DF001400000),
  (6, 6, 0x837351302909, 84, 0xC000107F000257F002000139F00B0004E7F00200023EF001008000209F00100018AF00100D001000107F00600015CF000108F006000124F00600013DF001440000),
  (6, 6, 0x855140302909, 81, 0x2009000257F0004F1F00200023EF000139F00A0010004F9F00100100800D001000128F002000512F006000107F006000124F00600013DF001400000),
  (7, 6, 0x735140302909, 116, 0x4E3F020CF020CF02018AF20204E4F2090107F9004E5F04E6FC004E7F04E8F04EAF02B2004F0F04F1F023EF004F4F04F7F0139F0A0209FA02110018AF04F9F018AF0020CF11004FEF1100107F880BDD00002F1100505F0509F0128F00108F0512F0108F0018AF6600107F051BF0107F00521F660052DF0534F0124F0B660058BF0500F013DF016140597F0059CF005A2F005ADF00502F005BAF),
  (5, 5, 0x7E51492909, 62, 0x20CF00200200900C00A00100018AF001001008000128F002000108F006000107F00600E00140000),
  (6, 6, 0x735149302909, 84, 0x20CF00200200900C0004E3F00200023EF000139F00A00100018AF00100100800D001000128F000108F006000107F00600055AF00600E001400000),
  (6, 6, 0x7E5140291F09, 81, 0x20CF00200200900C00A00100018AF00100100800A0020001A3F0004E4F000128F002000108F006000107F00600013DF001000566F006400000),
  (7, 7, 0x73514030291F09, 106, 0x20CF00200200900C0004E3F00200023EF000139F00A00100018AF00100100800D00100A0020001A3F0004E4F0001A1F000128F000108F006000107F00600055BF00600013DF001000566F0064000000),
  (5, 5, 0x7E51462909, 65, 0x20CF00200200900C000107F00A00100C001001000209F000128F002000108F006000107F006000157F00140000),
  (6, 6, 0x735146302909, 90, 0x20CF00200200900C000107F0004E3F00200023EF00B000002F00A00100C001001000209F00B001000128F000108F006000107F00600055CF006000157F001400000),
  (6, 6, 0x7E5140290E09, 84, 0x20CF00200200900C00A00200018AF000209F00E000209F00B00200018AF00020CF0004E4F000107F000128F002000108F006000107F006000141F00600059CF400000),
  (7, 7, 0x73514030290E09, 109, 0x20CF00200200900C0004E3F00200023EF000139F00A00200018AF000209F00E000209F00B000209F0001A5F00018AF00020CF0004E4F000107F00B000002F000128F000108F006000107F00600055DF00600059AF00600059CF4000000),
  (6, 6, 0x8A5146301F09, 84, 0xC00100100900C000107F00B00100023EF00B000002F00A0010001A3F00E000209F0001A1F000128F000108F006000107F00600055DF00600058EF006300000),
  (6, 6, 0x7E51461F0E09, 84, 0x20CF00200200900C000107F00A0020001A3F00E000209F00B00100C0010004E7F001000128F002000108F006000107F006000141F006000157F400000),
  (7, 7, 0x735146301F0E09, 109, 0x20CF00200200900C000107F0004E3F00200023EF00B000002F00A0020001A3F00E000209F0001A1F0004E4F00C00100B0010004E7F001000128F000108F006000107F00600055EF00600058FF006000157F4000000),
  (5, 5, 0x8858401F09, 62, 0xD00100200900100800A002000509F00100E000128F00200013DF001000107F006000141F00640000),
  (6, 6, 0x736158401F09, 84, 0x4E3F00200023EF00100D001002009000139F00100800A0020001A1F000509F00100E000128F00055FF00600013DF001000107F006000590F006400000),
  (6, 6, 0x7E5851401F09, 81, 0xD0010004E4F00200200900100800C00A002000509F0010001A3F00E000128F00200013DF00100051FF006000107F006000141F006400000),
  (6, 6, 0x855840301F09, 87, 0x18AF0010020090010080004E5F00200D001000139F00A002000509F00100E0001A1F000128F00200013DF001000107F006000560F006000591F006400000),
  (7, 7, 0x73585140301F09, 106, 0x1A5F0010004E3F00200200900100800C0004E4F00200D0010004E5F000139F00A002000509F0010001A3F00E0001A1F000128F00013DF001000520F006000107F006000560F006000591F0064000000),
  (6, 6, 0x8A8351301F09, 84, 0x1008000257F00100C000107F00D001000139F00B00023EF000209F001000209F000001F0001A3F0001A1F00013DF000107F006000108F006000560F006000591F006340000),
  (7, 7, 0x8A735140301F09, 103, 0x18AF00100020CF00018AF0010080004E3F000107F00C00D0010001BFF00B00023EF000139F000209F001000209F000001F0001A3F00E0001A1F00013DF00051AF000108F006000107F006000560F006000591F0063400000),
  (7, 7, 0x8A5140301F0E09, 103, 0x18AF00200200900C00B00200023EF000139F00A0020001A3F00E0001A1F00018AF00020CF0004ECF000107F00B000002F0001A5F000209F000128F000108F006000107F006000560F006000591F0060005A6F3000000),
  (6, 6, 0x73514C3D0E09, 81, 0x20CF00200200900C00A0020001A3F00E000209F0001A5F00018AF00100100800D001000128F000108F006000107F006000139F00600013DF400000),
  (6, 6, 0x7361403D0E09, 81, 0x20CF00200200900C00A0020001A1F000209F00E0001A5F00D00100100800D001000128F000108F006000107F00600013AF00600013DF400000),
  (7, 7, 0x7351403D300E09, 103, 0x20CF00200200900C00A0020001A3F00E000223F0020004E3F0004E4F0001A5F00018AF00100100800D00100D001000128F000108F006000107F006000593F006000549F00600013DF4000000),
  (6, 6, 0x7351493D0E09, 81, 0x20CF00200200900C00A00200023EF00E00B0001A5F00018AF00100100800D001000128F000108F006000107F00600E00600013DF400000),
  (6, 6, 0x735C403D0E09, 81, 0xA00200200900C00A0020001A1F00B000139F0001A5F00018AF00100100800D001000128F000108F006000107F006000121F00600013DF400000),
  (7, 7, 0x7351403D1F0E09, 103, 0x20CF00200200900C00A00200023EF000139F00A0020004E3F0004E4F0001A5F00018AF00100100800D0010001A1F001000128F000108F006000107F006000579F00600057AF00600013DF4000000),
  (6, 6, 0x73514C490E09, 81, 0x20CF00200200900023EF0020090001A3F00E00B0001A5F00018AF001001008001008000128F000108F00600E006000139F00600013DF400000),
  (5, 5, 0x7E66490E09, 62, 0x200900200900E000209F00D001001008001008000128F00200E006000141F00600013DF40000),
  (6, 6, 0x7E5149400E09, 81, 0x20CF0020020090001A3F0020090004E3F00D00100018AF001001008001008000128F002000108F006000141F00600E00600013DF400000),
  (6, 6, 0x736649300E09, 81, 0x200900200900E000209F0004E4F00200023EF0001A1F0001A5F00100800100800D001000128F00E006000595F006000568F00600013DF400000),
  (7, 7, 0x73514940300E09, 103, 0x20CF0020020090001A3F0020090004E3F0004E4F00200023EF0001A1F0004E6F0001A5F00018AF00100100800100800D001000128F000108F006000595F00600E006000568F00600013DF4000000),
  (5, 5, 0x7E5C490E09, 62, 0xA00200200900E000107F00D00100018AF001001008000128F00200E006000107F00600013DF40000),
  (6, 6, 0x735C49300E09, 81, 0xA00200200900E000107F0004E3F00200023EF000139F0001A5F00018AF00100100800D001000128F00E006000107F006000569F00600013DF400000),
  (6, 6, 0x7E51491F0E09, 81, 0x20CF00200200900C00A0020004E4F00D00100018AF001001008000502F001000128F002000108F006000107F00600E00600013DF400000),
  (7, 7, 0x735149301F0E09, 103, 0x20CF00200200900C0004E3F00200023EF000139F00A0020004E4F0004EDF0001A5F00018AF00100100800D001000502F001000128F000108F006000107F00600056AF00600E00600013DF4000000),
  (5, 5, 0x885C400E09, 59, 0xA00200200900E00D001000520F001001008000128F00200013AF006000107F00600013DF40000),
  (6, 6, 0x73615C400E09, 81, 0x4E3F00200A0020001A1F00B002009000139F00E0001A5F00D001000520F001001008000128F000121F00600013AF006000107F00600013DF400000),
  (5, 5, 0x7E665C0E09, 62, 0x200900A00200E000209F00D00100100800C001000128F002000107F006000141F00600013DF40000),
  (6, 6, 0x7E5C51400E09, 81, 0xA0020004E5F00200200900E0004E3F00D001000521F0010001A3F001001008000128F002000141F006000121F006000107F00600013DF400000),
  (6, 6, 0x73665C300E09, 81, 0x200900A00200E000209F0004E4F002000139F0001A1F0001A5F00100800C00100D001000128F000107F00600059DF00600056EF00600013DF400000),
  (6, 6, 0x855C40300E09, 84, 0xA00200200900E0004E7F0020001A1F000139F0001A3F001000522F00100100800D001000128F00200059DF006000107F00600056EF00600013DF400000),
  (7, 7, 0x735C5140300E09, 103, 0xA0020004E3F00200200900E0004E4F0004E5F0020001A1F0004E7F000139F0001A5F000522F0010001A3F00100100800D001000128F00059DF006000121F006000107F00600056EF00600013DF4000000),
  (6, 6, 0x7E5C401F0E09, 81, 0xA00200200900C00A0020004EDF00D00100018AF0010010080001A3F001000128F002000108F006000107F006000121F00600013DF400000),
  (7, 7, 0x735C40301F0E09, 103, 0xA00200200900C0004E3F00200023EF000139F00A0020004EDF0004F5F0001A5F00018AF00100100800D0010001A3F001000128F000108F006000107F00600056FF006000121F00600013DF4000000),
  (6, 6, 0x73664C1F0E09, 81, 0x2009002009000139F00B00A0020001A3F0001A1F0001A5F001008001008000524F001000128F000139F00600056CF00600059FF00600013DF400000),
  (7, 7, 0x73514C401F0E09, 103, 0x20CF00200200900023EF0020090004E3F00A0020001A3F0001A1F0004F5F0001A5F00018AF001001008001008000524F001000128F000108F00600056CF006000139F00600059FF00600013DF4000000),
  (6, 6, 0x73614C1F0E09, 81, 0x20CF002002009000139F000107F00A0020001A3F00E0001A5F00D001001008000524F001000128F000139F006000107F00600059FF00600013DF400000),
  (6, 6, 0x7E514C1F0E09, 84, 0x20CF00200200900C00A0020001A3F00E00D00100018AF001001008000524F001000139F002000108F006000107F00600059FF00600013DF400000),
  (7, 7, 0x73514C301F0E09, 103, 0x20CF00200200900C0004E3F0020004E4F00A0020001A3F00E0004FEF0001A5F00018AF00100100800D001000524F001000128F000108F006000107F006000139F00600059FF00600013DF4000000),
  (6, 6, 0x7366611F0E09, 81, 0x2009000257F002000139F00B00A00200E0001A1F0001A5F00100800D001000524F001000128F000107F00600056FF00600059FF00600013DF400000),
  (6, 6, 0x8851401F0E09, 78, 0x2009000257F00A0020004F1F00E00D001000508F001001008000524F001000128F00200013AF006000107F006000141F00600013DF400000),
  (7, 7, 0x736151401F0E09, 103, 0x4E3F00200023EF002002009000139F0004E4F00A0020001A1F0004F1F00E0001A5F00D001000508F001001008000524F001000128F000570F00600013AF006000107F0060005A0F00600013DF4000000),
  (7, 7, 0x736140301F0E09, 103, 0x20CF00200200900C00023EF0020004E8F00A0020001A3F00E000501F0001A5F00D00100100800D001000524F001000128F000108F006000107F00600013AF0060005A0F00600013DF4000000),
  (6, 6, 0x51401F0E0D09, 84, 0x44C4401A3F44E44018AF441441448440524F44144018AF40244240940A442441402440108F446440107F446440141F44644013DF446042444047AF04),
  (6, 6, 0x817E51401F0E, 81, 0x20CF00600020CF000128F000107F006000139F000139F00C000209F006000209F000001F0001A3F00E00D00100D00100018AF001001008000524F001440000),
  (6, 6, 0x7E66511F0E09, 81, 0x2009000257F00200A00200E0004F4F00D00100100800C001000524F001000128F002000107F006000546F006000141F00600013DF400000),
  (6, 6, 0x7E66401F0E09, 81, 0x200900200900A0020001A3F0004FFF00D001001008001008000524F001000128F002000108F006000552F006000141F00600013DF400000),
  (6, 6, 0x847E511F0E09, 84, 0xC000107F000257F002000209F000001F000209F0020001A3F00100800D00100018AF001000524F001000107F006000139F002000108F006000141F00600013DF440000),
  (7, 6, 0x7E51401F0E09, 116, 0x4EAF020CF020CF02018AF20204E3F2090107F9004E4F04E5FC0A0209FA020001F2004F2F04F6F01A3F004FBF0500FE0BDD02110018AF050EF018AF0020CF1100512F1100107F8800515F0519F0524F00209F1100566F04E6F0128F026200108F0548F0108F0018AF6600107F0553F0107F0055AF6600596F0599F0141F00209F66005C4F05CBF013DF404E7F005D5F005DBF005EAF005EDF005F2F),
  (6, 6, 0x837E511F0E09, 90, 0x200B00C000107F000257F002000209F000001F000209F0020001A3F00100800D00100018AF001000524F001000107F00600015CF002000108F0060005A6F00600013DF440000),
  (7, 7, 0x7E7351401F0E09, 109, 0x20CF00B00020CF00018AF000139F00B0004E3F000107F00C000209F00B000209F000001F0001A3F00E00D0010001BFF00018AF001001008000524F001000578F006000543F000108F006000107F0060005A6F00600013DF4400000),
  (7, 7, 0x7E5140301F0E09, 106, 0x20CF00200200900C00023EF0004F0F00A0020001A3F00E000223F00D00100018AF00100100800D001000524F001000128F002000108F006000107F00600056FF0060005A6F00600013DF4000000),
  (7, 7, 0x736651301F0E09, 103, 0x2009000257F0020004E9F002000139F0004EFF00A00200E0004F9F0001A1F0001A5F00100800C00100D001000524F001000128F000107F00600054BF006000578F0060005A6F00600013DF4000000),
  (7, 7, 0x736640301F0E09, 103, 0x20090020090004E9F00200023EF0004F5F00A0020001A3F000504F0001A1F0001A5F00100800100800D001000524F001000128F000108F006000557F006000578F0060005A6F00600013DF4000000),
  (7, 7, 0x837351301F0E09, 109, 0xC000107F000257F002000139F00B0004E7F00200023EF000209F000001F000209F0020001A3F0001A1F001008000511F00018AF00100D001000524F001000107F00600015CF000108F006000578F0060005A6F00600013DF4400000),
  (7, 7, 0x855140301F0E09, 106, 0x2009000257F0004F1F00200023EF000139F00A0020004FBF00E0001A1F0001A5F001000514F00100100800D001000524F001000128F00200054DF006000107F006000578F0060005A6F00600013DF4000000),
  (8, 7, 0x735140301F0E09, 146, 0x4E3F020CF020CF02018AF20204E4F2090107F9004E5F04E6FC004E7F04E8F04EAF02B2004F0F04F1F023EF004F4F04F7F0139F0A0209FA020001F2004F9F04FBF01A3F00502F0506FE0050BF050EF01A1F00511F0512F01A5F0018AF0514F018AF0020CF1100519F1100107F880BDD00002F110051CF0520F0524F00209F1100546F0548F0128F00108F054DF0108F0018AF6600107F0559F0107F00561F660056DF0573F0578F0B660059DF05A0F05A6F00209F66005CBF05D2F013DF405D8F005DCF005E2F005EEF005F1F005F4F005F8F),
  (5, 5, 0x7E51412909, 65, 0x55020CF55250250955C500107F5500ABF55155018AF551051458550128F552550108F550087F55605655013DF5510331F5055),
  (6, 6, 0x735141302909, 90, 0x55020CF55250250955C500107F5504E3F55255023EF450002F05B5500ABF55155018AF5510514585500C0F551550128F550108F550087F55605655003FF550087F55013DF5510331F50555),
  (6, 6, 0x7E51411F0E09, 90, 0x55020CF55250250955C500107F5500ABF5525501A3F050001F450209F5500C0F55155018AF5514510585504E4F551550128F552550108F550087F556056550026F550087F55013DF0331F50555),
  (7, 7, 0x735141301F0E09, 115, 0x55020CF55250250955C500107F5504E3F55255023EF450002F05B5500ABF5525501A3F050001F450209F5501A1F5501A5F55018AF5514510585500C0F5515504E4F551550128F550108F550087F55605655003FF550087F550026F550087F55013DF0331F505555),
  (7, 7, 0x735240301F0E09, 115, 0x5025025500DFF550091F55C050107F55004AF5500DFF450002F05B550139F5500ABF5500DFF050001F450209F55E5501A1F5501A5F4510515500DAF55008CF5500C0F5500DAF55002CF5500DAF550128F556056550107F550087F550040F550087F550027F550087F55013DF0331F055555),
  (7, 7, 0x73514030270E00, 115, 0x55020CF5500DFF5500DFF550091F55C550141F5500DFF55023EF550139F5500ABF5500DFF5501A3F550087F55E550087F5501A1F550087F5501A5F55018AF5500DAF5500DAF55008CF5500C0F5500DAF55013DF5500DAF502550027F50018AF550026F50E540002F50B5065465410331F555550),
  (7, 7, 0x735140381F0E00, 115, 0x55020CF5500DFF5500DFF550091F55C550128F5500DFF55023EF550087F550139F550087F5500ABF5500DFF5501A3F55E5501A1F550087F5501A5F55018AF5500DAF5500DAF55008CF5500C0F5500DAF550124F5500DAF502550040F50018AF55003FF500139F546506500001F540209F5410331F555550),
  (6, 6, 0x7E5140290900, 90, 0x55020CF5500DFF5500DFF550091F55C5500ABF5500DAF55018AF5500DAF5500DAF55008CF550128F5500DFF550108F550087F550107F550087F55013DF5500DAF50250255002CF50018AF5504E9F500107F5015415560331F55550),
  (7, 7, 0x73514030290900, 115, 0x55020CF5500DFF5500DFF550091F55C5504E3F5500DFF55023EF550139F5500ABF5500DAF55018AF5500DAF5500DAF55008CF5500C0F5500DAF550128F550108F550087F550107F550087F550124F550087F55013DF5500DAF50255002CF50018AF5504E9F500107F540002F50B5015415560331F555550),
  (7, 7, 0x7E51401F0E0900, 115, 0x55020CF5500DFF5500DFF550091F55C5500ABF5500DFF5501A3F55E5500C0F5500DAF55018AF5500DAF5500DAF55008CF5504E4F5500DAF550128F5500DFF550108F550087F550107F550087F550141F550087F55013DF50250255004AF50018AF5504E9F500107F500001F540209F5415560331F555550),
  (8, 8, 0x735140301F0E0900, 140, 0x55020CF5500DFF5500DFF550091F55C5504E3F5500DFF55023EF550139F5500ABF5500DFF5501A3F55E5501A1F5501A5F55018AF5500DAF5500DAF55008CF5500C0F5500DAF5504E4F5500DAF550128F550108F550087F550107F550087F5504E6F550087F5504E7F550087F55013DF5025504E8F50018AF5504E9F500107F540002F50B500001F540209F5415560331F5555550),
  (5, 5, 0x7E51422909, 65, 0x20CF00200200900C000107F00A00100018AF001001008000128F002000108F006000087F00600013DF00140000),
  (6, 6, 0x735142302909, 90, 0x20CF00200200900C000107F0004E3F00200023EF000084F00B00A00100018AF00100100800D001000128F000108F006000087F0060000BCF00600013DF001400000),
  (6, 6, 0x7E51421F0E09, 90, 0x20CF00200200900C000107F00A0020001A3F000083F000209F00D00100018AF0010010080004E4F001000128F002000108F006000087F0060000A3F00600013DF400000),
  (7, 7, 0x735142301F0E09, 115, 0x20CF00200200900C000107F0004E3F00200023EF000084F00B00A0020001A3F000083F000209F0001A1F0001A5F00018AF00100100800D0010004E4F001000128F000108F006000087F0060000BCF0060000A3F00600013DF4000000),
  (7, 7, 0x735340301F0E09, 115, 0xDFF00200200900C000107F0000C7F002000084F00B000139F00A002000083F000209F00E0001A1F0001A5F0000DAF00100100800D0010000A9F001000128F000087F006000107F0060000BDF0060000A4F00600013DF4000000),
  (7, 7, 0x73514030270E01, 115, 0x20CF00200200900C000141F00200023EF000139F00A0020001A3F00600E0060001A1F0060001A5F00018AF00100100800D00100013DF0010000DFF0000A4F00018AF0000A3F00E000084F00B000087F0060000DAF4000000),
  (7, 7, 0x735140381F0E01, 115, 0x20CF00200200900C000128F00200023EF006000139F00600A0020001A3F00E0001A1F0060001A5F00018AF00100100800D001000124F0010000DFF0000BDF00018AF0000BCF000139F000087F006000083F000209F0000DAF4000000),
  (6, 6, 0x7E5140290901, 90, 0x20CF00200200900C00A00100018AF001001008000128F002000108F006000107F00600013DF0010000DFF0020000A9F00018AF0004E9F000107F0000DAF001000087F400000),
  (7, 7, 0x73514030290901, 115, 0x20CF00200200900C0004E3F00200023EF000139F00A00100018AF00100100800D001000128F000108F006000107F006000124F00600013DF0010000DFF0000A9F00018AF0004E9F000107F000084F00B0000DAF001000087F4000000),
  (7, 7, 0x7E51401F0E0901, 115, 0x20CF00200200900C00A0020001A3F00E00D00100018AF0010010080004E4F001000128F002000108F006000107F006000141F00600013DF0000DFF0020000C7F00018AF0004E9F000107F000083F000209F0000DAF000087F4000000),
  (8, 8, 0x735140301F0E0901, 140, 0x20CF00200200900C0004E3F00200023EF000139F00A0020001A3F00E0001A1F0001A5F00018AF00100100800D0010004E4F001000128F000108F006000107F0060004E6F0060004E7F00600013DF0000DFF0004E8F00018AF0004E9F000107F000084F00B000083F000209F0000DAF000087F40000000),
  (4, 4, 0x7E51402A, 37, 0x20CF00200200900C00A00100018AF0010010084000),
  (5, 5, 0x735140302A, 56, 0x20CF00200200900C0004E3F00200023EF000139F00A00100018AF00100100800D00140000),
  (5, 5, 0x7E51401F0F, 56, 0x20CF00200200900C00A0020001A3F00E00D00100018AF0010010080004E4F00140000),
  (6, 6, 0x735140301F0F, 75, 0x20CF00200200900C0004E3F00200023EF000139F00A0020001A3F00E0001A1F0001A5F00018AF00100100800D0010004E4F001400000),
  (5, 5, 0x7E5140230E, 56, 0x20CF00200200900C00A0020001A3F00E00D00100018AF0010010080004E6F00140000),
  (6, 6, 0x73514030230E, 75, 0x20CF00200200900C0004E3F00200023EF000139F00A0020001A3F00E0001A1F0001A5F00018AF00100100800D0010004E6F001400000),
  (4, 4, 0x7F514029, 37, 0x20CF00200200900C00A00100018AF0010010084000),
  (5, 5, 0x7351403429, 56, 0x20CF00200200900C0004E3F00200023EF000139F00A00100018AF00100100800D00140000),
  (5, 5, 0x7F51401F0E, 56, 0x20CF00200200900C00A0020001A3F00E00D00100018AF0010010080004E4F00140000),
  (6, 6, 0x735140341F0E, 75, 0x20CF00200200900C0004E3F00200023EF000139F00A0020001A3F00E0001A1F0001A5F00018AF00100100800D0010004E4F001400000),
  (5, 5, 0x7451403029, 56, 0x20CF00200200900C0004E6F00200023EF000139F00A00100018AF00100100800D00140000),
  (6, 6, 0x745140301F0E, 75, 0x20CF00200200900C0004E5F00200023EF000139F00A0020001A3F00E0001A1F0001A5F00018AF00100100800D0010004E3F001400000),
  (5, 5, 0x7E51402903, 50, 0x20CF00200200900C00A00100018AF0010010080004E8F000108F000107F0004EEF40000),
  (6, 6, 0x735140302903, 72, 0x20CF00200200900C0004E3F00200023EF000139F00A00100018AF00100100800D0010004E5F000108F000107F0004E8F0004EEF400000),
  (6, 6, 0x7E51401F0E03, 72, 0x20CF00200200900C00A0020001A3F00E00D00100018AF0010010080004E4F0010004E8F000108F000107F0004ECF0004EEF400000),
  (7, 7, 0x735140301F0E03, 94, 0x20CF00200200900C0004E3F00200023EF000139F00A0020001A3F00E0001A1F0001A5F00018AF00100100800D0010004E4F0010004E6F000108F000107F0004E8F0004ECF0004EEF4000000),
  (6, 6, 0x85403027180E, 87, 0x200900023EF002000139F00A00200E0060001A1F006009002000107F00B006000209F0001A5F00100100800D00100013DF001008001400000),
  (7, 7, 0x7351403027180E, 112, 0x4E3F00200200900C000141F00200023EF000139F00A0020001A3F00600E0060001A1F00600900200018AF000107F00B006000209F0001A5F00016EF00100100800D00100013DF0010080014000000),
  (6, 6, 0x735840381F18, 87, 0x1A5F001002009001008000128F00200D001000139F00600A0020001A3F00100E0001A1F006009002008001000107F00600B000209F400000),
  (7, 7, 0x735140381F180E, 112, 0x174F00200200900C000128F00200023EF006000139F00600A0020001A3F00E0001A1F00600900200018AF000107F00600B000209F0001A5F0004E3F00100100800D001000124F0010080014000000),
  (5, 5, 0x7E51452918, 62, 0x23EF00200200900C00600A0010001A3F00100100800900200018AF00600096DF00800140000),
  (6, 6, 0x735145302918, 87, 0x175F00200200900C0060004E3F00200023EF000139F00600A0010001A3F00100100800D00100900200018AF00600096AF00B008001400000),
  (6, 6, 0x7E51451F180E, 87, 0x23EF00200200900C00600A0020001A3F00E00600900200018AF00600094FF000209F00D001000170F0010010080004E4F001008001400000),
  (7, 7, 0x735145301F180E, 112, 0x175F00200200900C0060004E3F00200023EF000139F00600A0020001A3F00E0060001A1F00900200018AF00600094CF00B000209F0001A5F000170F00100100800D0010004E4F0010080014000000),
  (7, 7, 0x735740301F180E, 112, 0x128F00200200900C006000144F00200023EF006000139F00A0020001A3F00600E0001A1F00900200600018AF000107F00B000209F0001A5F00013DF00100100800D001000126F0010080014000000),
  (6, 6, 0x7E5140291809, 87, 0x23EF00200200900C00A0010001A3F00100100800900200018AF000107F008001000128F002000126F0060004E7F00600013DF0010060004EFF400000),
  (6, 6, 0x854030291809, 87, 0x200900023EF002000139F00A00100100800D001009002000107F00B008001000128F002000175F006000124F00600013DF00100600020CF400000),
  (7, 7, 0x73514030291809, 112, 0x4E3F00200200900C0004E4F00200023EF000139F00A0010001A3F00100100800D00100900200018AF000107F00B008001000128F000126F0060004E8F006000124F00600013DF0010060004F0F4000000),
  (6, 6, 0x7E58401F1809, 87, 0xD00100200900100800A0020001A3F00100E009002008001000107F000209F000128F00200013DF001000170F006000141F00600600018AF400000),
  (7, 7, 0x735840301F1809, 112, 0x1A5F0010020090010080004E3F00200D001000139F00A0020001A3F00100E0001A1F009002008001000107F00B000209F000128F00013DF001000170F0060004EDF00600016EF00600600018AF4000000),
  (7, 7, 0x7E51401F180E09, 112, 0x23EF00200200900C00A0020001A3F00E00900200018AF000107F000209F00D0010004E4F0010010080004E7F001008001000128F002000144F0060004EAF006000141F0060060004F2F00013DF4000000),
  (7, 7, 0x8540301F180E09, 112, 0x200900023EF002000139F00A00200E0001A1F009002000107F00B000209F0001A5F00100100800D0010004E7F001008001000128F002000175F006000174F0060004F1F00600600020CF00013DF4000000),
  (8, 8, 0x735140301F180E09, 137, 0x4E3F00200200900C0004E4F00200023EF000139F00A0020001A3F00E0001A1F00900200018AF000107F00B000209F0001A5F0004E5F00100100800D0010004E7F001008001000128F0004EAF0060004EBF0060004EFF0060004F1F0060060004F3F00013DF40000000)]

def cert : List (ℕ × List ℕ × List ℕ) :=
  packed.map fun e => (e.1, decW WD 256 e.2.1 e.2.2.1, decA AD e.2.2.2.1 e.2.2.2.2)

set_option maxRecDepth 1000000 in
def rootAnns : List ℕ := decA AD 1023 0x504E3F0399F60087F60416F100DAF1013DF100DAF104A8F200DFF20128F200DFF201A5F100DAF10128F100DAF130504F050FF051AF0638F60087F60651F100DAF1013DF100DAF1065FF200DFF20128F200DFF201A5F100DAF10128F100DAF10414F066DF0671F0675F071EF60087F6072AF100DAF1013DF100DAF10730F200DFF20128F200DFF201A5F100DAF10128F100DAF10209F0209F0209F0209F0209F60087F60209F100DAF10209F100DAF10209F200DFF20209F200DFF20209F100DAF10209F100DAF104AFF0745F0749F074DF07F6F60087F60802F100DAF1013DF100DAF10817F200DFF20128F200DFF201A5F100DAF10128F100DAF1BBBBB60087F6B100DAF1B100DAF1B200DFF2B200DFF2B100DAF1B100DAF101A1F01A1F01A1F01A1F01A1F60087F601A1F100DAF1013DF100DAF101A1F200DFF20128F200DFF201A1F100DAF10128F100DAF1BBBBB60087F6B100DAF1B100DAF1B200DFF2B200DFF2B100DAF1B100DAF17081DF083CF085BF0ACFF60087F60AE4F100DAF1013DF100DAF10AF0F200DFF20128F200DFF201A5F100DAF10128F100DAF10107F0107F0107F0107F0107F60087F60107F100DAF10107F100DAF10107F200DFF20107F200DFF20107F100DAF10107F100DAF1EEEEE60087F6E100DAF1E100DAF1E200DFF2E200DFF2E100DAF1E100DAF10209F0209F0209F0209F0209F60087F60209F100DAF10209F100DAF10209F200DFF20209F200DFF20209F100DAF10209F100DAF10139F0139F0139F0139F0139F60087F60139F100DAF10139F100DAF10139F200DFF20139F200DFF20139F100DAF10139F100DAF1BBBBB60087F6B100DAF1B100DAF1B200DFF2B200DFF2B100DAF1B100DAF1EEEEE60087F6E100DAF1E100DAF1E200DFF2E200DFF2E100DAF1E100DAF1BBBBB60087F6B100DAF1B100DAF1B200DFF2B200DFF2B100DAF1B100DAF10AFCF0B2CF0B30F0B34F0B9AF60087F60B9FF100DAF1013DF100DAF10BA1F200DFF20128F200DFF201A5F100DAF10128F100DAF1018AF018AF018AF018AF018AF60087F6018AF100DAF1013DF100DAF1018AF200DFF20128F200DFF2018AF100DAF10128F100DAF101A3F01A3F01A3F01A3F01A3F60087F601A3F100DAF1013DF100DAF101A3F200DFF20128F200DFF201A3F100DAF10128F100DAF10209F0209F0209F0209F0209F60087F60209F100DAF10209F100DAF10209F200DFF20209F200DFF20209F100DAF10209F100DAF1023EF023EF023EF023EF023EF60087F6023EF100DAF1013DF100DAF1023EF200DFF20128F200DFF2023EF100DAF10128F100DAF1BBBBB60087F6B100DAF1B100DAF1B200DFF2B200DFF2B100DAF1B100DAF101A1F01A1F01A1F01A1F01A1F60087F601A1F100DAF1013DF100DAF101A1F200DFF20128F200DFF201A1F100DAF10128F100DAF1BBBBB60087F6B100DAF1B100DAF1B200DFF2B200DFF2B100DAF1B100DAF1CCCCC60087F6C100DAF1013DF100DAF1C200DFF20128F200DFF2C100DAF10128F100DAF10107F0107F0107F0107F0107F60087F60107F100DAF10107F100DAF10107F200DFF20107F200DFF20107F100DAF10107F100DAF1EEEEE60087F6E100DAF1E100DAF1E200DFF2E200DFF2E100DAF1E100DAF10209F0209F0209F0209F0209F60087F60209F100DAF10209F100DAF10209F200DFF20209F200DFF20209F100DAF10209F100DAF10139F0139F0139F0139F0139F60087F60139F100DAF10139F100DAF10139F200DFF20139F200DFF20139F100DAF10139F100DAF1BBBBB60087F6B100DAF1B100DAF1B200DFF2B200DFF2B100DAF1B100DAF1EEEEE60087F6E100DAF1E100DAF1E200DFF2E200DFF2E100DAF1E100DAF1BBBBB60087F6B100DAF1B100DAF1B200DFF2B200DFF2B100DAF1B100DAF1

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_ok : (match verify 13999302 [] cert with
      | some out => checkKids 13999302 out 8 gens.sublists rootAnns
      | none => false) = true := by decide +kernel

end PEqualNP.Outside.V_meta_123797__k9

theorem PEqualNP.Outside.V_meta_123797__k9 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999302 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999302 (5 * i.val + j.val)) C →
  9 ≤ C.size)) := by
  constructor
  · refine ⟨⟨[⟨.and, [2, 5]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [11, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [14, 9]⟩, ⟨.or, [12, 13]⟩, ⟨.not, [15]⟩, ⟨.and, [17, 16]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
    · simp [PEqualNP.MetaComplexity.FanInTwo]
    · decide +kernel
    · decide
    · decide +kernel
  · intro C hF hR hRep
    by_contra hlt
    have hs := PEqualNP.Outside.V_meta_123797__k9.bridge (N := 13999302) (by decide) C hF hR hRep
    exact PEqualNP.Outside.V_meta_123797__k9.lower' (T := 13999302) (K := 8) (by decide) (by decide) PEqualNP.Outside.V_meta_123797__k9.cert PEqualNP.Outside.V_meta_123797__k9.rootAnns PEqualNP.Outside.V_meta_123797__k9.cert_ok C.size (by omega) hs
