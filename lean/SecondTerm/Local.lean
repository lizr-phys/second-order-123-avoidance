import Init

/-! Local estimates with explicit constants; all times in this file are relative
to the cut under examination. The short and long bounds are deterministic. -/
namespace SecondTerm.Local

def near (x y a : Int) : Prop := x - y ≤ a ∧ y - x ≤ a

structure Scales (m b r t u : Int) : Prop where
  hb : 4*b ≤ m ∧ m < 4*b+4
  hr : 2*r ≤ m ∧ m < 2*r+2
  hu : 1 ≤ u
  ht : 10*u ≤ t
  hm : 200*t ≤ m

structure Regular (H O : Int → Int) (m t u : Int) : Prop where
  height : ∀ a c, near a 0 (4*m) → near c 0 (4*m) →
    near a c (100*t) → near (H a) (H c) u
  short : ∀ a c, near a 0 (4*m) → near c 0 (4*m) →
    near a c (100*t) → near (O a) (O c) u
  long : ∀ a c, near a 0 (4*m) → near c 0 (4*m) →
    near (O a) (O c) t

def score (H O : Int → Int) (r : Int) := 4*H 0 + O r - 2*O 0 + O (-r)

/-- a,b are cuts corresponding to the two compared positions. Each sign ε
encodes a direction of matching. The displacement identities are (3). -/
structure PairAt (H O : Int → Int) (m u a c d e : Int) : Prop where
  left : near a 0 (2*u)
  right : near c 0 (2*u)
  len1 : 0 ≤ d ∧ d ≤ 2*m
  len2 : 0 ≤ e ∧ e ≤ 2*m
  first : d = 2*H a + O (a+d) - O a
  second : e = 2*H c + O (c-e) - O c

variable {m b r t u a c d e : Int} {H O : Int → Int}

theorem rough (s : Scales m b r t u) (g : Regular H O m t u)
    (p : PairAt H O m u a c d e) :
    near d (2*H 0) (t+2*u) ∧ near e (2*H 0) (t+2*u) := by
  rcases s with ⟨hb,hr,hu,ht,hm⟩
  rcases p with ⟨la,lc,ld,le,fd,fe⟩
  unfold near at *
  have a₁ := g.height a 0 (by unfold near; omega) (by unfold near; omega) (by unfold near; omega)
  have c₁ := g.height c 0 (by unfold near; omega) (by unfold near; omega) (by unfold near; omega)
  have a₂ := g.long (a+d) a (by unfold near; omega) (by unfold near; omega)
  have c₂ := g.long (c-e) c (by unfold near; omega) (by unfold near; omega)
  unfold near at a₁ c₁ a₂ c₂
  omega

theorem replacement (s : Scales m b r t u) (g : Regular H O m t u)
    (p : PairAt H O m u a c d e)
    (lo : b-5*t < H 0) (hi : H 0 ≤ b+20*t) :
    near (d+e) (score H O r) (8*u) := by
  have ⟨h₁,h₂⟩ := rough s g p
  rcases s with ⟨hb,hr,hu,ht,hm⟩
  rcases p with ⟨la,lc,ld,le,fd,fe⟩
  unfold near at *
  have z₀ : near 0 0 (4*m) := by unfold near; omega
  have za : near a 0 (4*m) := by unfold near; omega
  have zc : near c 0 (4*m) := by unfold near; omega
  have sa : near a 0 (100*t) := by unfold near; omega
  have sc : near c 0 (100*t) := by unfold near; omega
  have a₁ := g.height a 0 za z₀ sa
  have c₁ := g.height c 0 zc z₀ sc
  have a₂ := g.short a 0 za z₀ sa
  have c₂ := g.short c 0 zc z₀ sc
  have d₃ := g.short (a+d) r (by unfold near; omega) (by unfold near; omega) (by unfold near; omega)
  have e₃ := g.short (c-e) (-r) (by unfold near; omega) (by unfold near; omega) (by unfold near; omega)
  unfold near at a₁ c₁ a₂ c₂ d₃ e₃
  unfold score
  omega

/-- Necessary estimate at an interior site with a nearby 1-to-0 transition. -/
theorem necessary (s : Scales m b r t u) (g : Regular H O m t u)
    (p : PairAt H O m u a c d e) (jump : d+e-1 ≤ m) :
    H 0 ≤ b + 5*t ∧ score H O r ≤ m + 20*u := by
  have ⟨h₁,h₂⟩ := rough s g p
  have ⟨hb,hr,hu,ht,hm⟩ := s
  unfold near at h₁ h₂
  have high : H 0 ≤ b + 5*t := by omega
  refine ⟨high,?_⟩
  by_cases z : H 0 ≤ b - 5*t
  · have x := g.long r 0 (by unfold near; omega) (by unfold near; omega)
    have y := g.long (-r) 0 (by unfold near; omega) (by unfold near; omega)
    unfold near at x y
    unfold score
    omega
  · have cmp := replacement s g p (by omega) (by omega)
    unfold near at cmp
    omega

/-- Sufficient estimate at an adjacent pair with opposite displacement signs.
The condition on the score is unnecessary for low sites. -/
theorem sufficient (s : Scales m b r t u) (g : Regular H O m t u)
    (p : PairAt H O m u a c d e) (hi : H 0 ≤ b+20*t)
    (cut : b-5*t < H 0 → score H O r ≤ m-20*u) :
    1+d+e ≤ m := by
  have ⟨hb,hr,hu,ht,hm⟩ := s
  by_cases z : H 0 ≤ b - 5*t
  · have ⟨h₁,h₂⟩ := rough s g p
    unfold near at h₁ h₂
    omega
  · have cmp := replacement s g p (by omega) hi
    have low := cut (by omega)
    unfold near at cmp
    omega

/-- Crossing a seam: the long-interval discrepancy may double. -/
theorem seam (s : Scales m b r t u) (x y : Int)
    (lx : x ≤ b-5*t) (ly : y ≤ x+1)
    (dx : d ≤ 2*x+2*t) (ey : e ≤ 2*y+2*t) : 1+d+e ≤ m := by
  rcases s with ⟨hb,hr,hu,ht,hm⟩
  omega

#print axioms replacement
#print axioms necessary
#print axioms sufficient
#print axioms seam
end SecondTerm.Local
