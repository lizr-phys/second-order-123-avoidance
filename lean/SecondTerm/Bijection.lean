import SecondTerm.Encoding

namespace SecondTerm.Encoding

def count (f : Nat → Bool) (b : Bool) (n : Nat) := (indices f b n).length

theorem step (f : Nat → Bool) (b : Bool) (n : Nat) :
    count f b (n+1) = count f b n + (if f n = b then 1 else 0) := by
  unfold count indices
  cases b <;> cases e : f n <;> simp [List.range_succ,e]

theorem mono (f : Nat → Bool) (b : Bool) {i j : Nat} (h : i ≤ j) :
    count f b i ≤ count f b j :=
  (List.Sublist.filter _ (List.range_sublist.mpr h)).length_le

theorem strict (f : Nat → Bool) (b : Bool) {i j : Nat} (h : i < j) (e : f i = b) :
    count f b i < count f b j := by
  have hh := mono f b (i:=i+1) (j:=j) h
  rw [step,e] at hh
  change count f b i + 1 ≤ count f b j
  simpa using hh

theorem kth (f : Nat → Bool) (b : Bool) (k n : Nat) (h : k < count f b n) :
    ∃ j, f j = b ∧ count f b j = k := by
  induction n with
  | zero => simp [count,indices] at h
  | succ n ih =>
    by_cases a : k < count f b n
    · exact ih a
    rw [step] at h
    split at h
    next eq => exact ⟨n,eq,by omega⟩
    next => omega

def Matched (a b : Nat → Bool) (i j : Nat) : Prop :=
  a i = b j ∧ count a (a i) i = count b (a i) j

theorem matched_rev {a b : Nat → Bool} {i j : Nat} (h : Matched a b i j) :
    Matched b a j i := by
  unfold Matched; rw [← h.1]; exact ⟨rfl,h.2.symm⟩

theorem matched_unique {a b : Nat → Bool} {i j k : Nat}
    (h : Matched a b i j) (v : Matched a b i k) : j = k := by
  have hj := h.2
  have hk := v.2
  by_cases je : j < k
  · have := strict b (a i) je h.1.symm; omega
  by_cases ke : k < j
  · have := strict b (a i) ke v.1.symm; omega
  omega

def Valid (n : Nat) (a b : Nat → Bool) : Prop :=
  (∀ i, n ≤ i → a i = false ∧ b i = false) ∧
  ones a n = ones b n ∧ (∀ i, ones b (i+1) ≤ ones a i)

theorem count_after {n : Nat} {a b : Nat → Bool}
    (z : ∀ i, n ≤ i → a i = false ∧ b i = false) (e : ones a n = ones b n)
    (c : Bool) {i : Nat} (hi : n ≤ i) : count a c i = count b c i := by
  induction i with
  | zero =>
    simp [count,indices]
  | succ i ih =>
    by_cases h : n ≤ i
    · rw [step,step,(z i h).1,(z i h).2,ih h]
    · have hn : i+1 = n := by omega
      rw [hn]
      cases c with
      | true => exact e
      | false =>
        unfold count
        have h₁ := partition a n
        have h₂ := partition b n
        omega

theorem match_exists {n : Nat} {a b : Nat → Bool}
    (z : ∀ i, n ≤ i → a i = false ∧ b i = false) (e : ones a n = ones b n)
    (i : Nat) : ∃ j, Matched a b i j := by
  by_cases h : i < n
  · have hh := strict a (a i) h rfl
    rw [count_after z e _ (Nat.le_refl n)] at hh
    obtain ⟨j,hj,hk⟩ := kth b (a i) _ n hh
    exact ⟨j,hj.symm,hk.symm⟩
  · have t := z i (by omega)
    exact ⟨i,t.1.trans t.2.symm,count_after z e _ (by omega)⟩

theorem match_pos {n : Nat} {a b : Nat → Bool} (v : Valid n a b) {i j : Nat}
    (m : Matched a b i j) : i < j ↔ a i = true := by
  have he := m.2
  have hp := v.2.2 j
  have hc : ones b j ≤ ones a j := Nat.le_trans (mono b true (Nat.le_succ j)) hp
  cases h : a i with
  | true =>
    rw [h] at he
    have bj := m.1.symm.trans h
    have t := strict b true (j:=j+1) (Nat.lt_succ_self j) bj
    change count b true (j+1) ≤ count a true j at hp
    constructor
    · intro; rfl
    · intro
      by_cases x : j ≤ i
      · have := mono a true x; omega
      omega
  | false =>
    rw [h] at he
    have hc₁ := partition a j
    have hc₂ := partition b j
    constructor
    · intro ij
      have t := strict a false ij h
      unfold count at he t
      omega
    · intro h'; contradiction

theorem valid_encode {n : Nat} (s : Perm) (fix : ∀ i, n ≤ i → s.f i = i) :
    Valid n (p s) (q s) := by
  refine ⟨?_,?_,strict_cut s⟩
  · intro i h
    have hg := s.gf i
    rw [fix i h] at hg
    simp [q,p,hg,fix i h]
  · have t := closes s n fix; unfold H at t; omega

theorem encode_match (s : Perm) (av : Avoids s) (i : Nat) : Matched (p s) (q s) i (s.f i) := by
  have t := rank_match s av i
  change count (p s) (p s i) (i+1) = count (q s) (p s i) (s.f i+1) at t
  rw [step,step,qp] at t
  exact ⟨(qp s i).symm,by omega⟩

theorem decode_unique {n : Nat} (a b : Nat → Bool) (v : Valid n a b) :
    ∃ s : Perm, Avoids s ∧ (∀ i, n ≤ i → s.f i = i) ∧ p s = a ∧ q s = b ∧
      ∀ t : Perm, Avoids t → p t = a → q t = b → t.f = s.f := by
  obtain ⟨z,e,r⟩ := v
  let f i := Classical.choose (match_exists z e i)
  have mf (i) : Matched a b i (f i) := Classical.choose_spec (match_exists z e i)
  have z' : ∀ i, n ≤ i → b i = false ∧ a i = false := fun i hi => ⟨(z i hi).2,(z i hi).1⟩
  let g i := Classical.choose (match_exists z' e.symm i)
  have mg (i) : Matched b a i (g i) := Classical.choose_spec (match_exists z' e.symm i)
  let s : Perm := ⟨f,g,fun i => matched_unique (mg (f i)) (matched_rev (mf i)),
    fun i => matched_unique (mf (g i)) (matched_rev (mg i))⟩
  have ps : p s = a := by
    funext i
    change decide (i < f i) = a i
    have h := match_pos (n:=n) ⟨z,e,r⟩ (mf i)
    cases e₀ : a i <;> simp [h,e₀]
  have qs : q s = b := by
    funext i
    unfold q
    rw [ps]
    exact (mg i).1.symm
  refine ⟨s,converse s ?_,?_,ps,qs,?_⟩
  · intro i j hij he
    rw [ps] at he
    have hi := (mf i).2
    have hj := (mf j).2
    rw [← he] at hj
    have st := strict a (a i) hij rfl
    change f i < f j
    by_cases h : f j ≤ f i
    · have := mono b (a i) h; omega
    omega
  · intro i h
    have t := z i h
    exact matched_unique (mf i) ⟨t.1.trans t.2.symm,count_after z e _ h⟩
  · intro t av hp hq
    funext i
    have tm := encode_match t av i
    rw [hp,hq] at tm
    exact matched_unique tm (mf i)

#print axioms valid_encode
#print axioms decode_unique
end SecondTerm.Encoding
