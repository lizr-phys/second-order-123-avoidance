import Init

/-!
Discrete four-letter Pitman transform. Lists have the most recent step first.
Both horizontal labels are preserved. This file uses only the Lean core library.
-/
namespace SecondTerm.Pitman

inductive Letter where
  | up | down | left | right
  deriving DecidableEq, Repr

open Letter

def dx : Letter → Int
  | up => 1
  | down => -1
  | _ => 0

def dz : Letter → Int
  | left => -1
  | right => 1
  | _ => 0

def height : List Letter → Int
  | [] => 0
  | s :: w => height w + dx s

def peak : List Letter → Int
  | [] => 0
  | s :: w => max (peak w) (height w + dx s)

def legal : List Letter → Prop
  | [] => True
  | s :: w => legal w ∧ 0 ≤ height w + dx s

def push (d a : Int) (s : Letter) : Letter × Int :=
  match s with
  | up => if d = a then (up, a+1) else (down, a)
  | down => (up, a)
  | left => (left, a)
  | right => (right, a)

def code : List Letter → List Letter
  | [] => []
  | s :: w => (push (height (code w)) (peak w) s).1 :: code w

theorem peak_bounds (w : List Letter) : 0 ≤ peak w ∧ height w ≤ peak w := by
  induction w with
  | nil => simp [peak, height]
  | cons s w ih =>
    simp only [peak, height, Int.max_def]
    split <;> omega

theorem push_correct (p a : Int) (hp : p ≤ a) (s : Letter) :
    let v := push (2*a-p) a s
    v.2 = max a (p+dx s) ∧
    2*a-p+dx v.1 = 2*max a (p+dx s)-(p+dx s) ∧ dz v.1 = dz s := by
  by_cases e : 2*a-p = a
  · cases s <;> simp [push, dx, dz, e, Int.max_def] <;> omega
  · cases s <;> simp [push, dx, dz, e, Int.max_def] <;> omega

theorem code_spec (w : List Letter) :
    height (code w) = 2 * peak w - height w ∧ legal (code w) ∧
    (code w).length = w.length ∧ (code w).map dz = w.map dz := by
  induction w with
  | nil => simp [height, peak, legal, code]
  | cons s w ih =>
    obtain ⟨e,ok,len,lab⟩ := ih
    obtain ⟨pa,pb⟩ := peak_bounds w
    obtain ⟨_,hc,hd⟩ := push_correct (height w) (peak w) pb s
    simp only [code, height, peak, e, hc, legal, ok, List.length_cons, len, List.map_cons, hd, lab]
    have H := peak_bounds (s::w)
    simp only [peak, height] at H
    simp only [true_and, and_true]
    omega

theorem step_peak (s : Letter) (w : List Letter) :
    (push (height (code w)) (peak w) s).2 = peak (s::w) := by
  rw [(code_spec w).1]
  exact (push_correct (height w) (peak w) (peak_bounds w).2 s).1

def pull (d a : Int) (s : Letter) : Letter × Int :=
  match s with
  | up => if a = d+1 then (up, d) else (down, a)
  | down => (up, a)
  | left => (left, a)
  | right => (right, a)

theorem left_inverse (d a : Int) (ha : a ≤ d) (s : Letter) :
    pull d (push d a s).2 (push d a s).1 = (s,a) := by
  have hn : a ≠ d+1 := by omega
  by_cases e : d = a
  · subst d; cases s <;> simp [push,pull,hn]
  · cases s <;> simp [push,pull,hn,e]

theorem right_inverse (d a : Int) (s : Letter) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (hb : a ≤ d + dx s) :
    let v := pull d a s
    0 ≤ v.2 ∧ v.2 ≤ d ∧ push d v.2 v.1 = (s,a) := by
  cases s with
  | up =>
    by_cases e : a = d+1
    · subst a; simp [pull,push,hd]
    · simp [dx] at hb; simp [pull,push,e,ha]; omega
  | down =>
    simp [dx] at hb
    have hn : d ≠ a := by omega
    simp [pull,push,ha,hn]; omega
  | left => simp [dx] at hb; simp [pull,push,ha,hb]
  | right => simp [dx] at hb; simp [pull,push,ha,hb]

def decode : List Letter → Int → List Letter
  | [], _ => []
  | s :: w, a =>
    let v := pull (height w) a s
    v.1 :: decode w v.2

theorem recover (w : List Letter) : decode (code w) (peak w) = w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    have le : peak w ≤ height (code w) := by
      rw [(code_spec w).1]
      have := (peak_bounds w).2
      omega
    simp only [code, decode, ← step_peak s w, left_inverse _ _ le s, ih]

theorem height_nonneg {w : List Letter} (hw : legal w) : 0 ≤ height w := by
  cases w with
  | nil => exact Int.le_refl 0
  | cons s w => exact hw.2

theorem decode_spec (y : List Letter) (h : legal y) (a : Int) (ha : 0 ≤ a) (hb : a ≤ height y) :
    code (decode y a) = y ∧ peak (decode y a) = a := by
  induction y generalizing a with
  | nil =>
    change a ≤ 0 at hb
    exact ⟨rfl, show (0:Int) = a by omega⟩
  | cons s y ih =>
    let u := pull (height y) a s
    have ok := right_inverse (height y) a s (height_nonneg h.1) ha hb
    obtain ⟨e,f⟩ := ih h.1 u.2 ok.1 ok.2.1
    change code (u.1 :: decode y u.2) = s :: y ∧ peak (u.1 :: decode y u.2) = a
    rw [code, ← step_peak, e, f]
    have H : push (height y) u.2 u.1 = (s,a) := ok.2.2
    rw [H]
    exact ⟨rfl,rfl⟩

/-- For each legal output, exactly one preimage for each possible running maximum. -/
theorem unique_lift (y : List Letter) (h : legal y)
    (a : Int) (ha : 0 ≤ a) (hb : a ≤ height y) :
    ∃ w, (code w = y ∧ peak w = a) ∧
      ∀ v, code v = y → peak v = a → v = w := by
  refine ⟨decode y a, decode_spec y h a ha hb, ?_⟩
  intro v hv he
  rw [← hv, ← he, recover]

#print axioms code_spec
#print axioms unique_lift
end SecondTerm.Pitman
