import Init

/-! Zero-based positions. A permutation of [0,n) is extended by the identity.
The height at cut k is computed using the first k bits, so the displacement
at index i uses the cut i+1. -/
namespace SecondTerm.Encoding

structure Perm where
  f : Nat → Nat
  g : Nat → Nat
  gf : ∀ i, g (f i) = i
  fg : ∀ j, f (g j) = j

variable (s : Perm)

def Avoids : Prop := ∀ i j k, i < j → j < k → s.f i > s.f j → s.f j > s.f k → False

theorem inj : Function.Injective s.f := Function.LeftInverse.injective (show Function.LeftInverse s.g s.f from s.gf)
theorem injG : Function.Injective s.g := Function.LeftInverse.injective (show Function.LeftInverse s.f s.g from s.fg)

private theorem transport {l k : List Nat} (nd : l.Nodup) {f : Nat → Nat}
    (hf : Function.Injective f) (h : ∀ x ∈ l, f x ∈ k) : l.length ≤ k.length := by
  have hm : (l.map f).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun ne eq => ne (hf eq)) nd)
  have sub : l.map f ⊆ k := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact h x hx
  simpa only [List.length_map] using hm.length_le_of_subset sub

theorem inversion (av : Avoids s) {i j : Nat} (hij : i < j) (h : s.f j < s.f i) :
    i < s.f i ∧ s.f j ≤ j := by
  constructor
  · have b : (List.range i).length ≤ ((List.range (s.f i)).erase (s.f j)).length := by
      apply transport List.nodup_range (inj s)
      intro x hx
      have xl := List.mem_range.mp hx
      have ne : s.f x ≠ s.f j := fun e => by have := inj s e; omega
      have ni : s.f x ≠ s.f i := fun e => by have := inj s e; omega
      rw [List.mem_erase_of_ne ne, List.mem_range]
      have hh : ¬s.f x > s.f i := fun u => av x i j xl hij u h
      omega
    rw [List.length_range,List.length_erase_of_mem (List.mem_range.mpr h),List.length_range] at b
    omega
  · have b : (List.range (s.f j)).length ≤ (List.range j).length := by
      apply transport List.nodup_range (injG s)
      intro x hx
      have xl := List.mem_range.mp hx
      have e := s.fg x
      have ne : s.g x ≠ j := by intro he; rw [he] at e; omega
      rw [List.mem_range]
      have hh : ¬j < s.g x := fun e₁ => av i j (s.g x) hij e₁ h (by omega)
      omega
    simpa only [List.length_range] using b

def p (i : Nat) : Bool := decide (i < s.f i)
def q (j : Nat) : Bool := p s (s.g j)
theorem qp (i : Nat) : q s (s.f i) = p s i := by simp [q,s.gf]

theorem ordered (av : Avoids s) {i j : Nat} (lt : i < j) (eq : p s i = p s j) :
    s.f i < s.f j := by
  have ne : s.f i ≠ s.f j := fun e => by have := inj s e; omega
  by_cases h : s.f j < s.f i
  · have ⟨a,b⟩ := inversion s av lt h
    have hb : ¬ j < s.f j := by omega
    simp [p, a, hb] at eq
  · omega

theorem converse (o : ∀ i j, i < j → p s i = p s j → s.f i < s.f j) :
    Avoids s := by
  intro i j k ij jk a b
  have p1 : p s i ≠ p s j := fun h => by have := o i j ij h; omega
  have p2 : p s j ≠ p s k := fun h => by have := o j k jk h; omega
  have p3 : p s i ≠ p s k := fun h => by have := o i k (by omega) h; omega
  cases h1 : p s i <;> cases h2 : p s j <;> cases h3 : p s k <;> simp_all

def indices (f : Nat → Bool) (b : Bool) (n : Nat) :=
  (List.range n).filter fun i => f i == b

theorem mem_indices {f : Nat → Bool} {b : Bool} {n i : Nat} :
    i ∈ indices f b n ↔ i < n ∧ f i = b := by
  simp [indices,List.mem_filter,List.mem_range]

theorem nd_indices (f : Nat → Bool) (b : Bool) (n : Nat) : (indices f b n).Nodup :=
  List.Pairwise.filter _ List.nodup_range

def ones (f : Nat → Bool) (n : Nat) := (indices f true n).length

theorem partition (f : Nat → Bool) (n : Nat) :
    (indices f false n).length + ones f n = n := by
  induction n with
  | zero => simp [indices,ones]
  | succ n ih =>
    unfold ones indices at *
    simp at ih
    cases e : f n <;> simp [List.range_succ,e] <;> omega

theorem rank_match (av : Avoids s) (i : Nat) :
    (indices (p s) (p s i) (i+1)).length =
      (indices (q s) (p s i) (s.f i+1)).length := by
  apply Nat.le_antisymm
  · apply transport (nd_indices _ _ _) (inj s)
    intro k hk
    obtain ⟨lt,he⟩ := mem_indices.mp hk
    apply mem_indices.mpr
    refine ⟨?_,(qp s k).trans he⟩
    by_cases e : k = i
    · subst k; omega
    · have := ordered s av (i:=k) (j:=i) (by omega) he; omega
  · apply transport (nd_indices _ _ _) (injG s)
    intro k hk
    obtain ⟨lt,he⟩ := mem_indices.mp hk
    change p s (s.g k) = p s i at he
    apply mem_indices.mpr
    refine ⟨?_,he⟩
    by_cases e : i < s.g k
    · have z := ordered s av e he.symm
      rw [s.fg] at z
      omega
    · omega

def H (n : Nat) : Int := (ones (p s) n : Int) - ones (q s) n
def O (n : Nat) : Int := (n : Int) - 2 * (ones (q s) n : Int)
def dist (i : Nat) : Int := if i < s.f i then (s.f i : Int) - i else (i : Int) - s.f i

theorem displacement (av : Avoids s) (i : Nat) :
    dist s i = 2 * H s (i+1) + O s (s.f i+1) - O s (i+1) := by
  have r := rank_match s av i
  unfold dist H O
  by_cases e : i < s.f i
  · simp only [e, ↓reduceIte]
    rw [show p s i = true by simp [p,e]] at r
    change ones (p s) (i+1) = ones (q s) (s.f i+1) at r
    omega
  · simp only [e, ↓reduceIte]
    rw [show p s i = false by simp [p,e]] at r
    have := partition (p s) (i+1)
    have := partition (q s) (s.f i+1)
    omega

theorem strict_cut (i : Nat) : ones (q s) (i+1) ≤ ones (p s) i := by
  apply transport (nd_indices _ _ _) (injG s)
  intro j hj
  obtain ⟨lt,e⟩ := mem_indices.mp hj
  have n : s.g j < j := by simpa [q,p,s.fg] using e
  exact mem_indices.mpr ⟨by omega,e⟩

theorem closes (n : Nat) (fix : ∀ i, n ≤ i → s.f i = i) : H s n = 0 := by
  have hg (i : Nat) (h : n ≤ i) : s.g i = i := by
    have z := s.gf i
    rwa [fix i h] at z
  have e : ones (p s) n = ones (q s) n := by
    apply Nat.le_antisymm
    · apply transport (nd_indices _ _ _) (inj s)
      intro i hi
      obtain ⟨lt,he⟩ := mem_indices.mp hi
      have z : s.f i < n := by
        by_cases h : n ≤ s.f i
        · have u := hg (s.f i) h; rw [s.gf] at u; omega
        · omega
      exact mem_indices.mpr ⟨z,(qp s i).trans he⟩
    · apply transport (nd_indices _ _ _) (injG s)
      intro i hi
      obtain ⟨lt,he⟩ := mem_indices.mp hi
      have z : s.g i < n := by
        by_cases h : n ≤ s.g i
        · have u := fix (s.g i) h; rw [s.fg] at u; omega
        · omega
      exact mem_indices.mpr ⟨z,he⟩
  unfold H; omega

#print axioms displacement
#print axioms closes
end SecondTerm.Encoding
