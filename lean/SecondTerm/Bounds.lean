import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.Layercake
import SecondTerm.Pitman
import SecondTerm.Bijection
import SecondTerm.Local
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Finset.Sort

/-!
# Counts and bounds for permutations avoiding 123
The final result Height.rate_bound is unconditional. Growth.comparison
is an implication to be used in the second-order reduction.
-/

/-! ## Growth -/

/-! The exact counting problem, the second order target, and analytic reductions.
No statement about the block ratio below is asserted without proof. -/
open Filter Topology
noncomputable section
namespace SecondTerm.Growth

def No123 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k, i < j → j < k → σ i < σ j → σ j < σ k → False

def Jump {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : ℕ) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 →
    (σ i).val ≤ (σ j).val + m ∧ (σ j).val ≤ (σ i).val + m

def count (n m : ℕ) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin n) // No123 σ ∧ Jump σ m}

def Rate (ρ : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, 0 < m →
    Tendsto (fun n : ℕ => (count n m : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 (ρ m))

def Expansion (ρ : ℕ → ℝ) (β : ℝ) : Prop :=
  Tendsto (fun m : ℕ => (m : ℝ)^2 * Real.sqrt m *
    (ρ m - 4 + 16 * Real.pi^2 / (m : ℝ)^2)) atTop (𝓝 (32 * Real.pi^2 * β))

def angle (m : ℕ) : ℝ := (2 * Real.pi) / (4 * ((m/4 : ℕ) : ℝ) + 6)
def eigen (m : ℕ) : ℝ := Real.cos (angle m) ^ 2
def ratio (ρ : ℕ → ℝ) (m : ℕ) : ℝ :=
  (ρ m / 4) ^ (m^2) / (eigen m) ^ (m^2)

def BlockLimit (ρ : ℕ → ℝ) (β : ℝ) : Prop :=
  Tendsto (fun m : ℕ => Real.sqrt m * (ratio ρ m - 1))
    atTop (𝓝 (8 * Real.pi^2 * β))

theorem sqrt_top : Tendsto (fun m : ℕ => Real.sqrt m) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem sqrt_over_sq : Tendsto (fun m : ℕ => Real.sqrt m / (m : ℝ)^2) atTop (𝓝 0) := by
  have hs : Tendsto (fun m : ℕ => Real.sqrt m / (m : ℝ)) atTop (𝓝 0) := by
    simp_rw [Real.sqrt_div_self]
    exact sqrt_top.inv_tendsto_atTop
  simpa only [div_div_eq_mul_div,div_div, sq] using hs.div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))

theorem remove_sqrt {y : ℕ → ℝ} {a : ℝ}
    (ha : Tendsto (fun m : ℕ => Real.sqrt m * y m) atTop (𝓝 a)) :
    Tendsto y atTop (𝓝 0) := by
  refine (ha.div_atTop sqrt_top).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have nz : Real.sqrt (m : ℝ) ≠ 0 := by positivity
  exact mul_div_cancel_left₀ _ nz

theorem log_correction {y : ℕ → ℝ} {a : ℝ}
    (ha : Tendsto (fun m : ℕ => Real.sqrt m * (y m - 1)) atTop (𝓝 a)) :
    Tendsto (fun m : ℕ => Real.sqrt m * Real.log (y m)) atTop (𝓝 a) := by
  have ht : Tendsto y atTop (𝓝 1) := by
    simpa using (remove_sqrt (y := fun m => y m - 1) ha).add_const 1
  have hy := ht.eventually (lt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))
  have hlo := ha.div ht one_ne_zero
  rw [div_one] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo ha ?_ ?_
  · filter_upwards [hy] with m hm
    have hp : 0 < y m := hm
    have k := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at k
    simp only [Pi.div_apply]
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    rw [sub_div,div_self hp.ne',one_div]
    linarith
  · filter_upwards [hy] with m hm
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hm) (Real.sqrt_nonneg _)

theorem log_cos_error {x : ℝ} (hx : |x| ≤ 1) :
    |Real.log (Real.cos x ^ 2) + x^2| ≤ 2*x^4 := by
  have sm : x^2 ≤ 1 := by
    have l := abs_le.mp hx
    nlinarith [l.1,l.2]
  have lo : 1 - x^2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  have hi := Real.cos_le_one x
  have cp : 0 < Real.cos x := by linarith
  have lt := Real.log_le_sub_one_of_pos (inv_pos.mpr cp)
  rw [Real.log_inv,← one_div] at lt
  have divb : 1 / Real.cos x ≤ 1 + x^2/2 + x^4 := by
    apply (div_le_iff₀ cp).2
    have hh := mul_le_mul_of_nonneg_left lo (show 0 ≤ 1+x^2/2+x^4 by positivity)
    nlinarith [mul_nonneg (sq_nonneg (x^2)) (sub_nonneg.mpr sm),sq_nonneg (x^2)]
  have c := Real.cos_bound hx
  rw [show |x|^4 = x^4 by rw [show (4:ℕ) = 2*2 by rfl, pow_mul, pow_mul, sq_abs]] at c
  rw [Real.log_pow]
  norm_num
  rw [abs_le]
  constructor
  · linarith
  · nlinarith [(abs_le.mp c).2,Real.log_le_sub_one_of_pos cp,sq_nonneg (x^2)]


theorem angle_limit :
    Tendsto (fun m : ℕ => Real.sqrt m * (2*Real.pi - (m : ℝ)*angle m))
      atTop (𝓝 0) := by
  have hz : Tendsto (fun m : ℕ => 12*Real.pi / Real.sqrt m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop sqrt_top
  have bounds (m : ℕ) (hm : 0 < m) :
      0 ≤ Real.sqrt m * (2*Real.pi - (m : ℝ)*angle m) ∧
      Real.sqrt m * (2*Real.pi - (m : ℝ)*angle m) ≤ 12*Real.pi / Real.sqrt m := by
    have h1 : (m : ℝ) ≤ 4 * ((m/4 : ℕ) : ℝ) + 6 := by
      exact_mod_cast (show m ≤ 4 * (m/4) + 6 by omega)
    have h2 : 4 * ((m/4 : ℕ) : ℝ) + 6 ≤ (m : ℝ) + 6 := by
      exact_mod_cast (show 4 * (m/4) + 6 ≤ m + 6 by omega)
    have gm : (0:ℝ) < m := by positivity
    have gd : (0:ℝ) < 4*((m/4 : ℕ) : ℝ)+6 := by positivity
    have sm := Real.sq_sqrt gm.le
    unfold angle
    constructor
    · apply mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr _)
      rw [← mul_div_assoc]
      apply (div_le_iff₀ gd).2
      nlinarith [Real.pi_pos]
    · have gs : 0 < Real.sqrt (m : ℝ) := by positivity
      apply (le_div_iff₀ gs).2
      rw [mul_right_comm,← sq, sm]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*Real.pi*(m:ℝ) by positivity),
        mul_le_mul_of_nonneg_left h1 (show 0 ≤ 12*Real.pi by positivity)]
  exact squeeze_zero' ((eventually_gt_atTop 0).mono fun m h => (bounds m h).1)
    ((eventually_gt_atTop 0).mono fun m h => (bounds m h).2) hz

theorem mass_limit :
    Tendsto (fun m : ℕ => (m : ℝ)*angle m) atTop (𝓝 (2*Real.pi)) := by
  have h := remove_sqrt (y := fun m : ℕ => 2*Real.pi - (m : ℝ)*angle m) angle_limit
  simpa using h.const_sub (2*Real.pi)

theorem angle_zero : Tendsto angle atTop (𝓝 0) := by
  refine (mass_limit.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  exact mul_div_cancel_left₀ _ (show (m : ℝ) ≠ 0 by positivity)

theorem band_limit :
    Tendsto (fun m : ℕ => Real.sqrt m * ((m : ℝ)^2 * Real.log (eigen m) + 4*Real.pi^2))
      atTop (𝓝 0) := by
  have a : Tendsto (fun m : ℕ => Real.sqrt m * (m : ℝ)^2 *
      (Real.log (eigen m) + (angle m)^2)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    have q := ((mass_limit.pow 4).const_mul 2).mul sqrt_over_sq
    rw [mul_zero] at q
    refine squeeze_zero' (Eventually.of_forall fun m => abs_nonneg _) ?_ q
    filter_upwards [eventually_gt_atTop (0:ℕ),
      angle_zero.abs.eventually (gt_mem_nhds (by simp : |(0:ℝ)| < 1))] with m hm hc
    simp only [Function.comp_apply,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (sq_nonneg (m:ℝ))]
    have z := log_cos_error (x:=angle m) (le_of_lt hc)
    refine (mul_le_mul_of_nonneg_left z (show 0 ≤ Real.sqrt m * (m:ℝ)^2 by positivity)).trans_eq ?_
    have gm : (0:ℝ) < m := by positivity
    field_simp
  have b := angle_limit.mul (mass_limit.const_add (2*Real.pi))
  rw [zero_mul] at b
  have z := a.add b
  rw [zero_add] at z
  refine z.congr' (Eventually.of_forall fun m => ?_)
  ring


theorem expansion_of_block {ρ : ℕ → ℝ} {β : ℝ}
    (pos : ∀ᶠ m in atTop, 0 < ρ m)
    (block : BlockLimit ρ β) : Expansion ρ β := by
  let z (m : ℕ) := Real.log (ρ m / 4)
  have hp : ∀ᶠ m in atTop, 0 < eigen m := by
    have h := ((Real.continuous_cos.tendsto (0:ℝ)).comp angle_zero).pow 2
    simp only [Real.cos_zero,one_pow] at h
    exact h.eventually (lt_mem_nhds zero_lt_one)
  have a := (log_correction (y:=ratio ρ) block).add band_limit
  rw [add_zero] at a
  have b : Tendsto (fun m : ℕ => Real.sqrt m * ((m:ℝ)^2*z m + 4*Real.pi^2)) atTop
      (𝓝 (8*Real.pi^2*β)) := by
    refine a.congr' ?_
    filter_upwards [pos,hp] with m hm hpm
    unfold ratio z
    rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow,Nat.cast_pow]
    ring
  have c : Tendsto (fun m : ℕ => (m:ℝ)^2*z m) atTop (𝓝 (-(4*Real.pi^2))) := by
    have t := remove_sqrt (y:=fun m : ℕ => (m:ℝ)^2*z m + 4*Real.pi^2) b
    have hc := t.sub_const (4*Real.pi^2)
    rw [zero_sub] at hc
    refine hc.congr' (Eventually.of_forall fun m => ?_)
    change (m:ℝ)^2*z m + 4*Real.pi^2 - 4*Real.pi^2 = (m:ℝ)^2*z m
    ring
  have d : Tendsto z atTop (𝓝 0) := by
    refine ((c.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R:=ℝ))).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    have gm : (0:ℝ) < m := by positivity
    field_simp
  have rem : Tendsto (fun m : ℕ => Real.sqrt m * (m:ℝ)^2 *
      (Real.exp (z m)-1-z m)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    have q := (c.pow 2).mul sqrt_over_sq
    rw [mul_zero] at q
    refine squeeze_zero' (Eventually.of_forall fun m => abs_nonneg _) ?_ q
    filter_upwards [eventually_gt_atTop (0:ℕ),
      d.abs.eventually (gt_mem_nhds (by simp : |(0:ℝ)| < 1))] with m hm hc
    simp only [Function.comp_apply,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (sq_nonneg (m:ℝ))]
    have est := Real.abs_exp_sub_one_sub_id_le (x:=z m) (le_of_lt hc)
    refine (mul_le_mul_of_nonneg_left est (show 0 ≤ Real.sqrt m * (m:ℝ)^2 by positivity)).trans_eq ?_
    have gm : (0:ℝ) < m := by positivity
    field_simp
  have hc := (b.add rem).const_mul 4
  rw [add_zero,show 4*(8*Real.pi^2*β) = 32*Real.pi^2*β by ring] at hc
  refine hc.congr' ?_
  filter_upwards [pos,eventually_gt_atTop (0:ℕ)] with m hm hm'
  have gm : (0:ℝ) < m := by positivity
  have he : Real.exp (z m) = ρ m / 4 := Real.exp_log (by positivity)
  change 4 * (Real.sqrt m * ((m:ℝ)^2*z m+4*Real.pi^2) +
    Real.sqrt m * (m:ℝ)^2 * (Real.exp (z m) - 1 - z m)) = _
  rw [he]
  field_simp
  ring

theorem comparison {ρ lo hi : ℕ → ℝ} {β : ℝ}
    (pos : ∀ᶠ m in atTop, 0 < ρ m)
    (lower : ∀ᶠ m in atTop, lo m ≤ ratio ρ m)
    (upper : ∀ᶠ m in atTop, ratio ρ m ≤ hi m)
    (hl : Tendsto (fun m : ℕ => Real.sqrt m * (lo m-1)) atTop (𝓝 (8*Real.pi^2*β)))
    (hu : Tendsto (fun m : ℕ => Real.sqrt m * (hi m-1)) atTop (𝓝 (8*Real.pi^2*β))) :
    Expansion ρ β := by
  apply expansion_of_block pos
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (lower.mono fun m h => mul_le_mul_of_nonneg_left (sub_le_sub h (le_refl (1:ℝ))) (Real.sqrt_nonneg _))
    (upper.mono fun m h => mul_le_mul_of_nonneg_left (sub_le_sub h (le_refl (1:ℝ))) (Real.sqrt_nonneg _))

#print axioms band_limit
#print axioms expansion_of_block
#print axioms comparison
end SecondTerm.Growth
end

/-! ## Counting -/

namespace SecondTerm.Counting
open Encoding

def ext {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  if h : i < n then (σ ⟨i,h⟩).val else i

theorem ext_in {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ext σ i = (σ i).val := by simp [ext]

theorem ext_out {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : ℕ) (h : n ≤ i) :
    ext σ i = i := by simp [ext, Nat.not_lt_of_le h]

theorem ext_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : ℕ) :
    ext σ.symm (ext σ i) = i := by
  by_cases h : i < n
  · let j : Fin n := ⟨i,h⟩
    change ext σ.symm (ext σ j) = j.val
    rw [ext_in,ext_in,Equiv.symm_apply_apply]
  · simp [ext,h]

def dual {n : ℕ} (σ : Equiv.Perm (Fin n)) := σ.trans Fin.revPerm

def toNatPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Perm :=
  ⟨ext (dual σ),ext (dual σ).symm,ext_inv (dual σ),ext_inv (dual σ).symm⟩

theorem image {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (toNatPerm σ).f i = (σ i).rev.val := ext_in (dual σ) i

theorem av_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Avoids (toNatPerm σ) ↔ Growth.No123 σ := by
  constructor
  · intro ha i j k ij jk hi hj
    apply ha i.val j.val k.val ij jk
    · rw [image,image]; exact Fin.rev_lt_rev.mpr hi
    · rw [image,image]; exact Fin.rev_lt_rev.mpr hj
  · intro ha i j k ij jk hi hj
    by_cases h : k < n
    · let x : Fin n := ⟨i,by omega⟩
      let y : Fin n := ⟨j,by omega⟩
      let z : Fin n := ⟨k,h⟩
      apply ha x y z ij jk
      · apply Fin.rev_lt_rev.mp
        change (toNatPerm σ).f x.val > (toNatPerm σ).f y.val at hi
        rw [image,image] at hi
        exact hi
      · apply Fin.rev_lt_rev.mp
        change (toNatPerm σ).f y.val > (toNatPerm σ).f z.val at hj
        rw [image,image] at hj
        exact hj
    · change ext (dual σ) j > ext (dual σ) k at hj
      rw [ext_out _ k (by omega)] at hj
      by_cases z : j < n
      · let y : Fin n := ⟨j,z⟩
        have hy := ext_in (dual σ) y
        change ext (dual σ) j = _ at hy
        rw [hy] at hj
        omega
      · rw [ext_out _ _ (by omega)] at hj
        omega

def GapWords (n m : ℕ) (a b : ℕ → Bool) : Prop :=
  ∀ i x y, i+1 < n → Matched a b i x → Matched a b (i+1) y → x ≤ y+m ∧ y ≤ x+m

theorem gap_iff {n m : ℕ} (σ : Equiv.Perm (Fin n)) (av : Growth.No123 σ) :
    GapWords n m (p (toNatPerm σ)) (q (toNatPerm σ)) ↔ Growth.Jump σ m := by
  have ha := (av_iff σ).mpr av
  constructor
  · intro gap i j h
    have z := encode_match _ ha j.val
    rw [image,h] at z
    have t := encode_match _ ha i.val
    rw [image] at t
    have b := gap i.val _ _ (by omega) t z
    rw [Fin.val_rev,Fin.val_rev] at b
    omega
  · intro jump i x y lo eqx eqy
    let j : Fin n := ⟨i,by omega⟩
    let k : Fin n := ⟨i+1,lo⟩
    have h := jump j k rfl
    have e₁ : x = (toNatPerm σ).f j := matched_unique eqx (encode_match _ ha i)
    have e₂ : y = (toNatPerm σ).f k := matched_unique eqy (encode_match _ ha (i+1))
    rw [e₁,e₂,image,image,Fin.val_rev,Fin.val_rev]
    omega

abbrev Family (n m : ℕ) :=
  {σ : Equiv.Perm (Fin n) // Growth.No123 σ ∧ Growth.Jump σ m}

abbrev Words (n m : ℕ) :=
  {w : (ℕ → Bool) × (ℕ → Bool) // Valid n w.1 w.2 ∧ GapWords n m w.1 w.2}

def encode {n m : ℕ} (σ : Family n m) : Words n m :=
  ⟨(p (toNatPerm σ.val),q (toNatPerm σ.val)),
    valid_encode _ (ext_out (dual σ.val)),(gap_iff σ.val σ.property.1).mpr σ.property.2⟩

theorem inject {n m : ℕ} : Function.Injective (@encode n m) := by
  intro x y h
  have p₁ : p (toNatPerm x.val) = p (toNatPerm y.val) := congrArg (fun z => z.val.1) h
  have q₁ : q (toNatPerm x.val) = q (toNatPerm y.val) := congrArg (fun z => z.val.2) h
  have hh : (toNatPerm x.val).f = (toNatPerm y.val).f := by
    funext i
    have hx := encode_match _ ((av_iff x.val).mpr x.property.1) i
    rw [p₁,q₁] at hx
    exact matched_unique hx (encode_match _ ((av_iff y.val).mpr y.property.1) i)
  apply Subtype.ext
  apply Equiv.ext
  intro i
  have t := congrFun hh i.val
  rw [image,image] at t
  exact Fin.rev_involutive.injective (Fin.ext t)

theorem restrict {n : ℕ} (s : Perm) (fix : ∀ i, n ≤ i → s.f i = i) :
    ∃ σ : Equiv.Perm (Fin n), toNatPerm σ = s := by
  have gf (i : ℕ) (h : n ≤ i) : s.g i = i := by
    have u := s.gf i; rwa [fix i h] at u
  have fi (i : Fin n) : s.f i.val < n := by
    by_contra h
    have z := gf (s.f i.val) (by omega); rw [s.gf] at z; omega
  have gi (i : Fin n) : s.g i.val < n := by
    by_contra h
    have z := fix (s.g i.val) (by omega); rw [s.fg] at z; omega
  let e : Equiv.Perm (Fin n) :=
    ⟨fun i => ⟨s.f i.val,fi i⟩,fun i => ⟨s.g i.val,gi i⟩,
      fun i => Fin.ext (s.gf i.val),fun i => Fin.ext (s.fg i.val)⟩
  let σ := dual e
  have f : (toNatPerm σ).f = s.f := by
    funext i
    by_cases h : i < n
    · let j : Fin n := ⟨i,h⟩
      change (toNatPerm σ).f j.val = s.f j.val
      rw [image]
      change (e j).rev.rev.val = _
      rw [Fin.rev_rev]
      rfl
    · exact (ext_out _ i (by omega)).trans (fix i (by omega)).symm
  have g : (toNatPerm σ).g = s.g := by
    funext i
    apply inj s
    have hh := (toNatPerm σ).fg i
    conv at hh => lhs; rw [f]
    exact hh.trans (s.fg i).symm
  refine ⟨σ,?_⟩
  generalize toNatPerm σ = v at f g ⊢
  cases v; cases s
  simp_all only

theorem surject {n m : ℕ} : Function.Surjective (@encode n m) := by
  rintro ⟨⟨a,b⟩,hv,hg⟩
  obtain ⟨s,hav,hfix,hp,hq,_⟩ := decode_unique a b hv
  obtain ⟨σ,he⟩ := restrict (n:=n) s hfix
  rw [← he] at hav hp hq
  have no := (av_iff σ).mp hav
  have bound : Growth.Jump σ m := by
    apply (gap_iff σ no).mp
    rw [hp,hq]; exact hg
  refine ⟨⟨σ,no,bound⟩,Subtype.ext ?_⟩
  exact Prod.ext hp hq

theorem count_words (n m : ℕ) : Growth.count n m = Nat.card (Words n m) :=
  Nat.card_congr (Equiv.ofBijective (@encode n m) ⟨inject,surject⟩)

#print axioms count_words
end SecondTerm.Counting

/-! ## Transfer -/

noncomputable section
open Filter Topology Matrix
namespace SecondTerm.Transfer
open Growth

theorem positive_counts (n m : ℕ) (hm : 0 < m) : 0 < count n m := by
  apply Nat.card_pos_iff.mpr
  refine ⟨⟨⟨Fin.revPerm,?_,?_⟩⟩,inferInstance⟩
  · intro i j k ij _ h _
    exact (not_lt_of_ge ij.le) (Fin.rev_lt_rev.mp h)
  · intro i j h
    change i.rev.val ≤ j.rev.val + m ∧ j.rev.val ≤ i.rev.val + m
    rw [Fin.val_rev,Fin.val_rev]
    omega

theorem positive_rate {ρ : ℕ → ℝ} (rate : Rate ρ) :
    ∀ᶠ m in atTop, 0 < ρ m := by
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  apply lt_of_lt_of_le (show (0:ℝ) < 1 by norm_num)
  apply ge_of_tendsto (rate m hm)
  apply Eventually.of_forall
  intro n
  exact Real.one_le_rpow (by exact_mod_cast (positive_counts n m hm)) (by positivity)

def mass (m L N : ℕ) := (count (N*L) m : ℝ) / 4^(N*L)
def root (N : ℕ) (x : ℝ) := x ^ ((N:ℝ)⁻¹)

theorem root_pow {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : 0 < N) :
    root N (x^N) = x := by
  unfold root
  rw [← Real.rpow_natCast_mul hx, mul_inv_cancel₀ (by positivity), Real.rpow_one]

theorem roots {ρ : ℕ → ℝ} (hr : Rate ρ) {m L : ℕ} (hm : 0 < m) (hl : 0 < L) :
    Tendsto (fun N => root N (mass m L N)) atTop (𝓝 ((ρ m / 4)^L)) := by
  have top : Tendsto (fun N : ℕ => N * L) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_right N hl) tendsto_id
  have h := (((hr m hm).comp top).div_const (4:ℝ)).pow L
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  change (((count (N*L) m:ℝ)^(((N*L:ℕ):ℝ)⁻¹))/4)^L = root N (mass m L N)
  rw [mass,root,Real.div_rpow (by positivity) (by positivity),div_pow,
    ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 4)]
  have hn : (N:ℝ) ≠ 0 := by positivity
  have hl' : (L:ℝ) ≠ 0 := by positivity
  rw [Nat.cast_mul,show ((N:ℝ)*L)⁻¹ * L = (N:ℝ)⁻¹ by field_simp,
    show (N:ℝ)*L*(N:ℝ)⁻¹ = L by field_simp, Real.rpow_natCast]

theorem roots_prefactor {c p : ℝ} (hc : 0 < c) (hp : 0 ≤ p) :
    Tendsto (fun N => root N (c * p^N)) atTop (𝓝 p) := by
  have h := (tendsto_const_nhds (x:=c)).rpow
    (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop (Or.inl hc.ne')
  have h' := h.mul_const p
  rw [Real.rpow_zero,one_mul] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  unfold root
  rw [Real.mul_rpow hc.le (pow_nonneg hp N),show (p^N)^((N:ℝ)⁻¹) = p from root_pow hp hN]
  rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {K : Matrix ι ι ℝ} {v : ι → ℝ} {p : ℝ}

theorem pow_entry (hk : ∀ i j, 0 ≤ K i j) (N : ℕ) (i j : ι) :
    0 ≤ (K^N) i j := by
  induction N generalizing j with
  | zero => rw [pow_zero, Matrix.one_apply]; split <;> simp
  | succ N ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (ih a) (hk _ _)

theorem power_at (eig : K *ᵥ v = p • v) (N : ℕ) (i : ι) :
    (∑ j, (K^N) i j * v j) = p^N * v i := by
  have h : K^N *ᵥ v = p^N • v := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [pow_succ,← mulVec_mulVec,eig,mulVec_smul,ih,smul_smul,pow_succ']
  exact congrFun h i

theorem upper_power (hk : ∀ i j, 0 ≤ K i j) (hv : ∀ i, 0 ≤ v i)
    (o : ι) (v0 : 0 < v o) (eig : K *ᵥ v = p • v) (N : ℕ) :
    (K^N) o o ≤ p^N := by
  apply le_of_mul_le_mul_right _ v0
  rw [← power_at eig N o]
  exact Finset.single_le_sum (f := fun j => (K^N) o j * v j)
    (fun j _ => mul_nonneg (pow_entry hk N o j) (hv j)) (Finset.mem_univ _)

theorem lower_power (hk : ∀ i j, 0 ≤ K i j) (o : ι)
    (eig : K *ᵥ v = p • v) {d : ℝ} (ret : ∀ j, d * v j ≤ K j o) (N : ℕ) :
    d * (p^N * v o) ≤ (K^(N+1)) o o := by
  rw [← power_at eig N o,pow_succ,Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (ret j) (pow_entry hk N o j)

theorem from_lower {ρ : ℕ → ℝ} (rate : Rate ρ) {m L : ℕ} (hm : 0 < m) (hl : 0 < L)
    (hk : ∀ i j, 0 ≤ K i j) (o : ι) (hv : 0 < v o) (hp : 0 < p)
    (eig : K *ᵥ v = p • v) {d : ℝ} (hd : 0 < d) (ret : ∀ j, d * v j ≤ K j o)
    (bound : ∀ N, (K^N) o o ≤ mass m L N) :
    p ≤ (ρ m / 4)^L := by
  apply le_of_tendsto_of_tendsto
    (roots_prefactor (show 0 < d*v o/p by positivity) hp.le) (roots rate hm hl)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  cases N with
  | zero => omega
  | succ k =>
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    rw [show d*v o/p * p^(k+1) = d*(p^k*v o) by rw [pow_succ]; field_simp]
    exact (lower_power hk o eig ret k).trans (bound _)

theorem from_upper {ρ : ℕ → ℝ} (rate : Rate ρ) {m L : ℕ} (hm : 0 < m) (hl : 0 < L)
    (hk : ∀ i j, 0 ≤ K i j) (hv : ∀ i, 0 ≤ v i)
    (o : ι) (v0 : 0 < v o) (hp : 0 ≤ p) (eig : K *ᵥ v = p • v)
    (bound : ∀ N, mass m L N ≤ (K^N) o o) :
    (ρ m / 4)^L ≤ p := by
  apply le_of_tendsto (roots rate hm hl)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  exact (Real.rpow_le_rpow (show 0 ≤ mass m L N by unfold mass; positivity)
    ((bound N).trans (upper_power hk hv o v0 eig N)) (show 0 ≤ (N:ℝ)⁻¹ by positivity)).trans_eq
    (root_pow hp hN)

#print axioms from_upper
#print axioms from_lower
#print axioms positive_rate
end SecondTerm.Transfer
end

/-! ## Rate -/

/-! A direct submultiplicative proof of existence of the growth rate.
Cut by position, standardize both segments, and encode membership on just
the 2m values near the cut. This uses no Perron--Frobenius theorem. -/
open Filter Topology
noncomputable section
namespace SecondTerm.RateProof
open Growth Counting Encoding

private theorem pigeon (s : Perm) (i : ℕ) (h : i < s.f i) :
    ∃ k, i < k ∧ s.f k ≤ i := by
  by_contra! none
  have sub (x : Fin (i+1)) : s.g x.val ≤ i := by
    by_contra! a
    have b := none _ a
    rw [s.fg] at b
    omega
  let f : Fin (i+1) → Fin (i+1) := fun x => ⟨s.g x.val,by have := sub x; omega⟩
  have hi : Function.Injective f := fun x y e => Fin.ext (injG s (congrArg Fin.val e))
  obtain ⟨x,he⟩ := Finite.surjective_of_injective hi ⟨i,by omega⟩
  have eq : s.g x.val = i := congrArg Fin.val he
  have t := s.fg x.val
  rw [eq] at t
  omega

private theorem pigeon' (s : Perm) (i : ℕ) (h : s.f i < i) :
    ∃ k, k < i ∧ i ≤ s.f k := by
  by_contra! none
  let f : Fin i → Fin i := fun x => ⟨s.f x.val,none _ x.isLt⟩
  have hi : Function.Injective f := fun x y e => Fin.ext (inj s (congrArg Fin.val e))
  obtain ⟨x,he⟩ := Finite.surjective_of_injective hi ⟨s.f i,h⟩
  have eq : s.f x.val = s.f i := congrArg Fin.val he
  have := inj s eq
  omega

theorem band_gap {n m : ℕ} (s : Perm) (av : Avoids s)
    (fix : ∀ i, n ≤ i → s.f i = i)
    (jump : ∀ i, i+1 < n → s.f i ≤ s.f (i+1)+m ∧ s.f (i+1) ≤ s.f i+m)
    (i : ℕ) (hi : i < n) : s.f i ≤ i+m ∧ i ≤ s.f i+m := by
  constructor
  · by_cases h : i < s.f i
    · let P (k : ℕ) := i < k ∧ s.f k ≤ i
      have ex : ∃ k, P k := pigeon s i h
      classical
      let k := Nat.find ex
      have hk : i < k ∧ s.f k ≤ i := Nat.find_spec ex
      have kn : k < n := by
        by_contra! g
        have := fix k g; omega
      have p : s.f (k-1) ≤ s.f k + m := by
        have j := jump (k-1) (by omega)
        rw [show k-1+1=k by omega] at j; exact j.1
      by_cases e : k-1 = i
      · rw [e] at p; omega
      have z : ¬ P (k-1) := Nat.find_min ex (by change k-1 < k; omega)
      unfold P at z
      have w : ¬s.f i > s.f (k-1) := fun t => av i (k-1) k (by omega) (by omega) t (by omega)
      omega
    · omega
  · by_cases h : s.f i < i
    · obtain ⟨j,hj,gj⟩ := pigeon' s i h
      let P (k : ℕ) := i ≤ s.f k
      classical
      let k := Nat.findGreatest P i
      have hk : i ≤ s.f k := Nat.findGreatest_spec (P:=P) hj.le gj
      have kb : k ≤ i := Nat.findGreatest_le _
      have ne : k ≠ i := by intro e; rw [e] at hk; omega
      have z : ¬ P (k+1) := Nat.findGreatest_is_greatest (P:=P) (n:=i) (by change k < k+1; omega) (by omega)
      unfold P at z
      have p := (jump k (by omega)).1
      by_cases e : k+1 = i
      · rw [e] at p; omega
      have w : ¬s.f (k+1) > s.f i := fun t => av k (k+1) i (by omega) (by omega) (by omega) t
      omega
    · omega

theorem anti_diagonal {n m : ℕ} (x : Family n m) (i : Fin n) :
    n ≤ i.val + (x.val i).val + m + 1 ∧ i.val + (x.val i).val + 1 ≤ n+m := by
  have j (k : ℕ) (hk : k+1 < n) :
      (toNatPerm x.val).f k ≤ (toNatPerm x.val).f (k+1) + m ∧
      (toNatPerm x.val).f (k+1) ≤ (toNatPerm x.val).f k + m :=
    (gap_iff x.val x.property.1).mpr x.property.2 k _ _ hk
      (encode_match _ ((av_iff x.val).mpr x.property.1) k)
      (encode_match _ ((av_iff x.val).mpr x.property.1) (k+1))
  have z := band_gap (toNatPerm x.val) ((av_iff _).mpr x.property.1) (ext_out (dual x.val)) j i.val i.isLt
  rw [image,Fin.val_rev] at z
  omega

#print axioms anti_diagonal


private theorem compress {k n m : ℕ} (f : Fin k ↪o Fin n) (i j : Fin k)
    (h : (f i).val ≤ (f j).val + m) : i.val ≤ j.val+m := by
  by_cases ij : j.val ≤ i.val
  · have a (a : ℕ) (lo : j.val ≤ a) (hi : a < k) :
        (f j).val + a ≤ (f ⟨a,hi⟩).val + j.val := by
      induction a with
      | zero =>
        have he : j = ⟨0,hi⟩ := Fin.ext (by change j.val = 0; omega)
        rw [he]
      | succ a ih =>
        by_cases e : j.val = a+1
        · have he : j = ⟨a+1,hi⟩ := Fin.ext e
          rw [he]
        · have ha : a < k := by omega
          have s := ih (by omega) ha
          have t : (f ⟨a,ha⟩).val < (f ⟨a+1,hi⟩).val := f.strictMono (by exact Nat.lt_succ_self a)
          omega
    have t := a i.val ij i.isLt
    change (f j).val + i.val ≤ (f i).val + j.val at t
    omega
  · omega

def seg {n : ℕ} (σ : Equiv.Perm (Fin n)) {k : ℕ} (pos : Fin k → Fin n) :=
  Finset.univ.image (fun i => σ (pos i))

theorem seg_card {n k : ℕ} (σ : Equiv.Perm (Fin n)) {pos : Fin k → Fin n}
    (hp : Function.Injective pos) : (seg σ pos).card = k := by
  unfold seg
  rw [Finset.card_image_of_injective _ (show Function.Injective (fun i => σ (pos i))
    from σ.injective.comp hp)]
  simp

theorem standardize {n k m : ℕ} (x : Family n m) (pos : Fin k → Fin n)
    (hp : StrictMono pos) (step : ∀ i j : Fin k, j.val = i.val+1 → (pos j).val = (pos i).val+1) :
    ∃ y : Family k m, ∀ i, (seg x.val pos).orderEmbOfFin (seg_card x.val hp.injective)
      (y.val i) = x.val (pos i) := by
  let s := seg x.val pos
  have hs : s.card = k := seg_card x.val hp.injective
  let ord := s.orderIsoOfFin hs
  let f := s.orderEmbOfFin hs
  have mem (i) : x.val (pos i) ∈ s := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  let g := fun i => ord.symm ⟨x.val (pos i),mem i⟩
  have eq (i) : f (g i) = x.val (pos i) :=
    congrArg Subtype.val (ord.apply_symm_apply ⟨x.val (pos i),mem i⟩)
  have inj : Function.Injective g := by
    intro i j h
    apply hp.injective
    apply x.val.injective
    rw [← eq,← eq j,h]
  let e := Equiv.ofBijective g ⟨inj,Finite.surjective_of_injective inj⟩
  have h (i) : f (e i) = x.val (pos i) := eq i
  refine ⟨⟨e,?_,?_⟩,h⟩
  · intro i j l ij jl a b
    apply x.property.1 (pos i) (pos j) (pos l) (hp ij) (hp jl)
    · rw [← h i, ← h j]; exact f.strictMono a
    · rw [← h j, ← h l]; exact f.strictMono b
  · intro i j ij
    obtain ⟨u,v⟩ := x.property.2 _ _ (step _ _ ij)
    rw [← h i,← h j] at u v
    exact ⟨compress f _ _ u,compress f _ _ v⟩

def front (k l : ℕ) (i : Fin k) : Fin (k+l) := ⟨i.val,by omega⟩
def back (k l : ℕ) (i : Fin l) : Fin (k+l) := ⟨k+i.val,by omega⟩

theorem front_mono (k l) : StrictMono (front k l) := fun _ _ h => h
theorem back_mono (k l) : StrictMono (back k l) := by
  intro i j e
  change k+i.val < k+j.val
  omega

theorem front_std {k l m : ℕ} (x : Family (k+l) m) :
    ∃ y : Family k m, ∀ i, (seg x.val (front k l)).orderEmbOfFin
      (seg_card x.val (front_mono k l).injective) (y.val i) = x.val (front k l i) :=
  standardize x (front k l) (front_mono k l) (fun _ _ h => h)

theorem back_std {k l m : ℕ} (x : Family (k+l) m) :
    ∃ y : Family l m, ∀ i, (seg x.val (back k l)).orderEmbOfFin
      (seg_card x.val (back_mono k l).injective) (y.val i) = x.val (back k l i) :=
  standardize x (back k l) (back_mono k l) (by
    intro i j h
    change k+j.val = k+i.val+1
    omega)

theorem partition_seg {k l : ℕ} (x : Equiv.Perm (Fin (k+l))) (v : Fin (k+l)) :
    v ∈ seg x (back k l) ↔ v ∉ seg x (front k l) := by
  constructor
  · intro hb hf
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hb
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hf
    have e : back k l i = front k l j := x.injective (hi.trans hj.symm)
    have h : k+i.val = j.val := congrArg Fin.val e
    omega
  · intro h
    obtain ⟨i,rfl⟩ := x.surjective v
    by_cases c : i.val < k
    · exact False.elim (h (Finset.mem_image.mpr ⟨⟨i.val,c⟩,Finset.mem_univ _,rfl⟩))
    · let j : Fin l := ⟨i.val-k,by omega⟩
      have he : back k l j = i := Fin.ext (show k + (i.val-k) = i.val by omega)
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,congrArg x he⟩


def marks {k l m : ℕ} (x : Family (k+l) m) (t : Fin (2*m)) : Bool :=
  decide (∃ v ∈ seg x.val (front k l), v.val + m = l + t.val)

theorem marks_determine {k l m : ℕ} (x y : Family (k+l) m) (h : marks x = marks y) :
    seg x.val (front k l) = seg y.val (front k l) := by
  have incl (u v : Family (k+l) m) (he : marks u = marks v) :
      seg u.val (front k l) ⊆ seg v.val (front k l) := by
    intro z hz
    by_contra no
    have hb := (partition_seg v.val z).mpr no
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hz
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hb
    have ai := anti_diagonal u (front k l i)
    have aj := anti_diagonal v (back k l j)
    change u.val (front k l i) = z at hi
    change v.val (back k l j) = z at hj
    rw [hi] at ai
    rw [hj] at aj
    simp only [front,back] at ai aj
    let t : Fin (2*m) := ⟨z.val + m - l, by omega⟩
    have heq : z.val + m = l + t.val := by simp only [t]; omega
    have has : marks u t = true := by
      apply decide_eq_true
      exact ⟨z,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩,heq⟩
    rw [he] at has
    unfold marks at has
    obtain ⟨w,hw,hw'⟩ := of_decide_eq_true has
    have same : w = z := Fin.ext (by omega)
    exact no (same ▸ hw)
  exact Finset.Subset.antisymm (incl x y h) (incl y x h.symm)

def parts {k l m : ℕ} (x : Family (k+l) m) :
    (Family k m × Family l m) × (Fin (2*m) → Bool) :=
  ((Classical.choose (front_std x),Classical.choose (back_std x)), marks x)

theorem embed_eq {a n : ℕ} {s t : Finset (Fin n)} (h : s = t)
    (hs : s.card = a) (ht : t.card = a) (i j : Fin a) (e : i = j) :
    s.orderEmbOfFin hs i = t.orderEmbOfFin ht j := by subst s; subst i; rfl

theorem parts_injective {k l m : ℕ} : Function.Injective (@parts k l m) := by
  intro x y eq
  have e : marks x = marks y := congrArg Prod.snd eq
  have ef := marks_determine x y e
  have eb : seg x.val (back k l) = seg y.val (back k l) := by
    ext z; rw [partition_seg,partition_seg,ef]
  have f : Classical.choose (front_std x) = Classical.choose (front_std y) :=
    congrArg (fun z => z.1.1) eq
  have b : Classical.choose (back_std x) = Classical.choose (back_std y) :=
    congrArg (fun z => z.1.2) eq
  apply Subtype.ext
  apply Equiv.ext
  intro i
  by_cases hi : i.val < k
  · let j : Fin k := ⟨i.val,hi⟩
    have he : front k l j = i := rfl
    rw [← he,← Classical.choose_spec (front_std x) j,← Classical.choose_spec (front_std y) j]
    exact embed_eq ef _ _ _ _ (by rw [f])
  · let j : Fin l := ⟨i.val-k,by omega⟩
    have he : back k l j = i := Fin.ext (show k+(i.val-k)=i.val by omega)
    rw [← he,← Classical.choose_spec (back_std x) j,← Classical.choose_spec (back_std y) j]
    exact embed_eq eb _ _ _ _ (by rw [b])

theorem submul (k l m : ℕ) :
    Growth.count (k+l) m ≤ Growth.count k m * Growth.count l m * 2^(2*m) := by
  have h := Nat.card_le_card_of_injective (@parts k l m) parts_injective
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fun,Nat.card_fin,
      show Nat.card Bool = 2 by simp] at h
  exact h

#print axioms parts_injective
#print axioms submul


def overhead (m : ℕ) := (2:ℝ)^(2*m)
def cost (m n : ℕ) := Real.log (Growth.count n m) + Real.log (overhead m)

theorem log_sub {m : ℕ} (hm : 0 < m) : Subadditive (cost m) := by
  intro k l
  have p (i : ℕ) : 0 < (Growth.count i m : ℝ) :=
    by exact_mod_cast Transfer.positive_counts i m hm
  have ho : 0 < overhead m := by unfold overhead; positivity
  have h : (Growth.count (k+l) m : ℝ) ≤ (Growth.count k m : ℝ)*Growth.count l m * overhead m := by
    unfold overhead; exact_mod_cast submul k l m
  have t := Real.log_le_log (p _) h
  rw [Real.log_mul (mul_pos (p k) (p l)).ne' ho.ne',
    Real.log_mul (p k).ne' (p l).ne'] at t
  unfold cost
  linarith

theorem single_rate (m : ℕ) (hm : 0 < m) :
    ∃ rateVal : ℝ, Tendsto (fun n : ℕ => (Growth.count n m : ℝ)^((n:ℝ)⁻¹)) atTop (𝓝 rateVal) := by
  have positive (n : ℕ) : 1 ≤ (Growth.count n m : ℝ) :=
    by exact_mod_cast Transfer.positive_counts n m hm
  have low : BddBelow (Set.range fun n : ℕ => cost m n / (n : ℝ)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    have h : 1 ≤ overhead m := one_le_pow₀ (by norm_num)
    exact div_nonneg (add_nonneg (Real.log_nonneg (positive _)) (Real.log_nonneg h)) (Nat.cast_nonneg _)
  let u := log_sub hm
  have t := u.tendsto_lim low
  have r : Tendsto (fun n : ℕ => Real.log (overhead m) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨Real.exp u.lim,?_⟩
  have g := (t.sub r).rexp
  rw [sub_zero] at g
  refine g.congr' (Eventually.of_forall fun n => ?_)
  change Real.exp (cost m n / (n:ℝ) - Real.log (overhead m) / (n:ℝ)) =
    (Growth.count n m : ℝ)^((n:ℝ)⁻¹)
  rw [Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one (positive n))]
  unfold cost
  congr 1
  ring

theorem rate_exists : ∃ ρ : ℕ → ℝ, Growth.Rate ρ := by
  let ρ := fun m => if h : 0 < m then Classical.choose (single_rate m h) else (0:ℝ)
  refine ⟨ρ,?_⟩
  intro m hm
  simp only [ρ, hm]
  exact Classical.choose_spec (single_rate m hm)

#print axioms rate_exists
end SecondTerm.RateProof
end

/-! ## Strip -/

open Matrix
noncomputable section
namespace SecondTerm.Strip

def theta (h a : ℕ) := (a:ℝ) * Real.pi / (2*(h:ℝ)+3)
def wave (x z c : ℝ) := c * Real.sin ((2*x+1)*z)
def vec (h a : ℕ) (i : Fin (h+1)) := wave i.val (theta h a) (2 / Real.sqrt (2*(h:ℝ)+3))
def lam (h a : ℕ) := Real.cos (theta h a) ^ 2

def band (h : ℕ) : Matrix (Fin (h+1)) (Fin (h+1)) ℝ :=
  Matrix.of fun i j =>
    ((if i.val = j.val + 1 then 1 else 0) +
     (if i = j then if i.val = 0 then 1 else 2 else 0) +
     (if j.val = i.val + 1 then 1 else 0)) / 4

theorem symm (h : ℕ) : (band h)ᵀ = band h := by
  ext i j
  by_cases he : i = j
  · subst i; rfl
  · simp only [transpose_apply,band,of_apply,he,Ne.symm he,↓reduceIte]
    ring

theorem wave_step (x z c : ℝ) :
    (wave (x-1) z c + 2*wave x z c + wave (x+1) z c) / 4 =
      Real.cos z ^ 2 * wave x z c := by
  unfold wave
  rw [show (2*(x-1)+1)*z = (2*x+1)*z-2*z by ring,
      show (2*(x+1)+1)*z = (2*x+1)*z+2*z by ring,
      Real.sin_add,Real.sin_sub,Real.cos_two_mul]
  ring

theorem wave_bottom (z c : ℝ) : wave (-1) z c = -wave 0 z c := by
  norm_num [wave]

theorem wave_top (h a : ℕ) (c : ℝ) : wave ((h:ℝ)+1) (theta h a) c = 0 := by
  have hn : 0 < 2*(h:ℝ)+3 := by positivity
  unfold wave theta
  rw [show (2*((h:ℝ)+1)+1)*((a:ℝ)*Real.pi/(2*(h:ℝ)+3)) = (a:ℝ)*Real.pi by
    field_simp
    ring, Real.sin_nat_mul_pi,mul_zero]

theorem lower_sum {h : ℕ} (i : Fin (h+1)) (z c : ℝ) :
    (∑ j : Fin (h+1), (if i.val = j.val+1 then (1:ℝ) else 0) * wave j.val z c)
     + (if i.val = 0 then 1 else 2) * wave i.val z c =
     wave ((i.val:ℝ)-1) z c + 2 * wave i.val z c := by
  by_cases e : i.val = 0
  · simp [e,wave_bottom]
    ring
  let k : Fin (h+1) := ⟨i.val-1,by omega⟩
  have hk : i.val = k.val + 1 := by dsimp [k]; omega
  have ck : (k.val:ℝ) = (i.val:ℝ)-1 := by
    have hcast : (i.val:ℝ) = (k.val:ℝ)+1 := by exact_mod_cast hk
    linarith
  rw [Finset.sum_eq_single k]
  · simp only [hk, one_mul, ite_true, Nat.succ_ne_zero,ite_false]
    push_cast
    ring_nf
  · intro j _ ne
    have t : i.val ≠ j.val + 1 := fun hj => ne (Fin.ext (by omega))
    simp [t]
  · simp

theorem upper_sum {h : ℕ} (i : Fin (h+1)) (a : ℕ) (c : ℝ) :
    (∑ j : Fin (h+1), (if j.val = i.val+1 then (1:ℝ) else 0) * wave j.val (theta h a) c) =
     wave ((i.val:ℝ)+1) (theta h a) c := by
  by_cases e : i.val = h
  · rw [e,wave_top]
    apply Finset.sum_eq_zero
    intro j _
    have hj : j.val ≠ h+1 := by omega
    simp [hj]
  let k : Fin (h+1) := ⟨i.val+1,by omega⟩
  rw [Finset.sum_eq_single k]
  · simp [k]
  · intro j _ ne
    have t : j.val ≠ i.val + 1 := fun hj => ne (Fin.ext hj)
    simp [t]
  · simp

theorem eigen (h a : ℕ) : band h *ᵥ vec h a = lam h a • vec h a := by
  ext i
  simp only [mulVec,dotProduct,band,Matrix.of_apply,vec,lam,Pi.smul_apply,smul_eq_mul,
    div_mul_eq_mul_div,add_mul,← Finset.sum_div,Finset.sum_add_distrib]
  let c := 2 / Real.sqrt (2*(h:ℝ)+3)
  have diag : (∑ j : Fin (h+1), (if i = j then (if i.val = 0 then (1:ℝ) else 2) else 0)
      * wave j.val (theta h a) c) = (if i.val = 0 then 1 else 2) * wave i.val (theta h a) c := by
    simp [ite_mul]
  rw [diag,lower_sum,upper_sum,wave_step]

theorem eigen_power (h a n : ℕ) :
    (band h)^n *ᵥ vec h a = (lam h a)^n • vec h a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,← mulVec_mulVec,eigen,mulVec_smul,ih,smul_smul,pow_succ']
    
/-- Matrix form of the first-maximum weight. The left run has top k, the right
run has top k+1. The peak is attained by the step between the two runs. -/
theorem first_peak (k l r : ℕ) :
    ((vec k 1 ᵥ* (band k)^l) (Fin.last k)) * (1/4) *
      (((band (k+1))^r *ᵥ vec (k+1) 1) (Fin.last (k+1))) =
    (1/4) * lam k 1 ^ l * lam (k+1) 1 ^ r *
      vec k 1 (Fin.last k) * vec (k+1) 1 (Fin.last (k+1)) := by
  rw [← mulVec_transpose,transpose_pow,symm,eigen_power,eigen_power]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

#print axioms eigen
#print axioms first_peak
end SecondTerm.Strip
end

/-! ## Spectrum -/

open Matrix
noncomputable section
namespace SecondTerm.Strip

theorem theta_range {h a : ℕ} (ha : 1 ≤ a) (ha' : a ≤ h+1) :
    0 < theta h a ∧ theta h a < Real.pi / 2 := by
  have r : 0 < 2*(h:ℝ)+3 := by positivity
  have z : (a:ℝ) ≤ (h:ℝ)+1 := by exact_mod_cast ha'
  have p := Real.pi_pos
  unfold theta
  constructor
  · positivity
  · apply (div_lt_iff₀ r).2
    nlinarith only [p,mul_le_mul_of_nonneg_right z p.le]

theorem cos_pos {h a : ℕ} (ha : 1 ≤ a) (ha' : a ≤ h+1) : 0 < Real.cos (theta h a) := by
  obtain ⟨z,t⟩ := theta_range ha ha'
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith,t⟩

theorem lam_strict {h a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ h+1) :
    lam h b < lam h a := by
  have x := theta_range ha (le_trans hab.le hb)
  have y := theta_range (le_trans ha hab.le) hb
  have lt : theta h a < theta h b :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast hab) Real.pi_pos)
      (by positivity)
  exact (sq_lt_sq₀ (cos_pos (le_trans ha hab.le) hb).le (cos_pos ha (le_trans hab.le hb)).le).2
    (Real.cos_lt_cos_of_nonneg_of_le_pi x.1.le (by linarith [y.1,y.2]) lt)

theorem principal_pos (h : ℕ) (i : Fin (h+1)) : 0 < vec h 1 i := by
  have v : (i.val:ℝ) ≤ h := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  have p := Real.pi_pos
  have g : 0 < 2*(h:ℝ)+3 := by positivity
  unfold vec wave theta
  simp only [Nat.cast_one,one_mul]
  refine mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ g).2
  nlinarith only [p,mul_le_mul_of_nonneg_right v p.le]


theorem telescope (x z : ℝ) :
    4 * Real.sin ((2*x+1)*z)^2 * Real.sin (2*z) =
    2 * Real.sin (2*z) - (Real.sin (4*(x+1)*z) - Real.sin (4*x*z)) := by
  rw [Real.sin_sub_sin,show (4*(x+1)*z-4*x*z)/2 = 2*z by ring,
    show (4*(x+1)*z+4*x*z)/2 = 2*((2*x+1)*z) by ring,
    Real.cos_two_mul,Real.sin_sq]
  ring

theorem sine_norm {h a : ℕ} (ha : 1 ≤ a) (ha' : a ≤ h+1) :
    4 * (∑ i : Fin (h+1), Real.sin ((2*(i.val:ℝ)+1)*theta h a)^2) = 2*(h:ℝ)+3 := by
  let z := theta h a
  let f (i : ℕ) := Real.sin (4*(i:ℝ)*z)
  have ff : f (h+1) = -Real.sin (2*z) := by
    unfold f
    push_cast
    have r : 0 < 2*(h:ℝ)+3 := by positivity
    rw [show 4*((h:ℝ)+1)*z = (2*a:ℕ)*Real.pi - 2*z by
      unfold z theta
      push_cast
      field_simp
      ring,Real.sin_nat_mul_pi_sub,show (-1:ℝ)^(2*a) = 1 by rw [pow_mul]; norm_num,one_mul]
  have f0 : f 0 = 0 := by simp [f]
  obtain ⟨u,v⟩ := theta_range ha ha'
  have pos : 0 < Real.sin (2*z) :=
    Real.sin_pos_of_pos_of_lt_pi (by unfold z; positivity) (by unfold z; linarith)
  rw [Fin.sum_univ_eq_sum_range (fun i => Real.sin ((2*(i:ℝ)+1)*z)^2)]
  apply mul_right_cancel₀ pos.ne'
  rw [Finset.mul_sum,Finset.sum_mul]
  have eq (i : ℕ) : 4 * Real.sin ((2*(i:ℝ)+1)*z)^2 * Real.sin (2*z) =
      2 * Real.sin (2*z) - (f (i+1)-f i) := by
    unfold f
    push_cast
    exact telescope i z
  simp_rw [eq]
  rw [Finset.sum_sub_distrib,Finset.sum_range_sub,ff,f0,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul]
  push_cast
  ring

theorem unit {h a : ℕ} (ha : 1 ≤ a) (ha' : a ≤ h+1) : vec h a ⬝ᵥ vec h a = 1 := by
  have r : 0 < 2*(h:ℝ)+3 := by positivity
  unfold dotProduct vec wave
  simp_rw [← sq, mul_pow, ← Finset.mul_sum]
  rw [div_pow,Real.sq_sqrt r.le]
  have hn := sine_norm ha ha'
  field_simp
  linarith only [hn]

theorem orth {h a b : ℕ} (ne : lam h a ≠ lam h b) : vec h a ⬝ᵥ vec h b = 0 := by
  have e := Matrix.dotProduct_mulVec (vec h a) (band h) (vec h b)
  rw [← mulVec_transpose, symm, eigen, eigen,dotProduct_smul,smul_dotProduct,
    smul_eq_mul,smul_eq_mul] at e
  exact (mul_eq_zero.mp (show (lam h a - lam h b) * (vec h a ⬝ᵥ vec h b) = 0 by
    rw [sub_mul,← e,sub_self])).resolve_left (sub_ne_zero.mpr ne)

def basis (h : ℕ) : Matrix (Fin (h+1)) (Fin (h+1)) ℝ := Matrix.of fun i j => vec h (j.val+1) i

theorem orthogonal (h : ℕ) : (basis h)ᵀ * basis h = 1 := by
  ext i j
  rw [Matrix.one_apply]
  change vec h (i.val+1) ⬝ᵥ vec h (j.val+1) = _
  split
  · next e => subst j; exact unit (by omega) (by omega)
  · next e =>
    apply orth
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun z => e (Fin.ext z)) with lt | gt
    · exact (lam_strict (by omega) (by omega) (by omega)).ne'
    · exact (lam_strict (by omega) (by omega) (by omega)).ne

theorem spectral_formula (h n : ℕ) (i j : Fin (h+1)) :
    (band h ^ n) i j = ∑ a : Fin (h+1),
      lam h (a.val+1) ^ n * vec h (a.val+1) i * vec h (a.val+1) j := by
  have hh : basis h * (basis h)ᵀ = 1 := mul_eq_one_comm.mp (orthogonal h)
  have hw : (band h ^ n) * basis h * (basis h)ᵀ = band h ^ n := by rw [mul_assoc,hh,mul_one]
  rw [← hw, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  change ((band h ^ n) *ᵥ vec h (a.val+1)) i * vec h (a.val+1) j = _
  rw [eigen_power,Pi.smul_apply,smul_eq_mul]

#print axioms unit
#print axioms spectral_formula

end SecondTerm.Strip
end

/-! ## Height -/

/-! Deterministic upper strip. A downward inversion across a cut of
height H has length at least 2H-1. In a 321-avoiding permutation,
some adjacent drop is at least as large as that inversion. -/
namespace SecondTerm.Height
open Encoding Counting

theorem drop {n m : ℕ} (s : Perm) (av : Avoids s)
    (jump : ∀ i, i+1 < n → s.f i ≤ s.f (i+1) + m)
    (i j : ℕ) (ij : i < j) (jn : j < n) : s.f i ≤ s.f j + m := by
  by_cases low : s.f i ≤ s.f j
  · omega
  let P (k : ℕ) := i < k ∧ s.f k ≤ s.f j
  have ex : ∃ k, P k := ⟨j,ij,le_rfl⟩
  classical
  let k := Nat.find ex
  have t : i < k ∧ s.f k ≤ s.f j := Nat.find_spec ex
  have b : k ≤ j := Nat.find_min' ex ⟨ij,le_rfl⟩
  have p := jump (k-1) (by omega)
  rw [show k-1+1 = k by omega] at p
  by_cases eq : k-1 = i
  · rw [eq] at p; omega
  have h : ¬ P (k-1) := Nat.find_min ex (by change k-1 < k; omega)
  unfold P at h
  have z : ¬ s.f i > s.f (k-1) :=
    fun v => av i (k-1) j (by omega) (by omega) v (by omega)
  omega

theorem inc {u v : ℕ} (f : ℕ → Bool) (c : Bool) (h : u ≤ v) :
    count f c v + u ≤ count f c u + v := by
  induction v with
  | zero =>
    have eq : u = 0 := by omega
    rw [eq]
  | succ v ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | a
    · omega
    have p := ih (by omega)
    rw [step]
    split <;> omega

theorem strip {n m : ℕ} (s : Perm) (av : Avoids s)
    (fix : ∀ i, n ≤ i → s.f i = i)
    (jump : ∀ i, i+1 < n → s.f i ≤ s.f (i+1) + m) (k : ℕ) :
    0 ≤ H s k ∧ 2*H s k ≤ (m:ℤ)+1 := by
  have z := strict_cut s k
  have u : count (q s) true k ≤ count (p s) true k :=
    (mono (q s) true (Nat.le_succ _)).trans z
  change 0 ≤ (count (p s) true k:ℤ) - count (q s) true k ∧
    2*((count (p s) true k:ℤ) - count (q s) true k) ≤ (m:ℤ)+1
  refine ⟨by omega,?_⟩
  by_cases eq : count (q s) true k = count (p s) true k
  · omega
  have pp : count (p s) false k + count (p s) true k = k := partition _ _
  have pq : count (q s) false k + count (q s) true k = k := partition _ _
  let a := count (p s) true k - 1
  obtain ⟨i,pi,ri⟩ := kth (p s) true a k (by dsimp [a]; omega)
  have ik : i < k := by
    by_contra! h
    have := mono (p s) true h
    dsimp [a] at ri
    omega
  have x := (encode_match s av i).2
  rw [pi] at x
  have up : k ≤ s.f i := by
    by_contra! h
    have b := qp s i
    rw [pi] at b
    have := strict (q s) true h b
    dsimp [a] at ri
    omega
  have left := inc (q s) true up
  obtain ⟨y,by',ry⟩ := kth (q s) false (count (p s) false k) k (by omega)
  have yk : y < k := by
    by_contra! h
    have := mono (q s) false h
    omega
  let j := s.g y
  have pj : p s j = false := by'
  have fj : s.f j = y := s.fg y
  have t := (encode_match s av j).2
  rw [pj,fj] at t
  have kj : k ≤ j := by
    by_contra! h
    have := strict (p s) false h pj
    omega
  have jn : j < n := by
    by_contra! h
    have := fix j h
    omega
  have right := inc (q s) false yk.le
  have key := drop s av jump i j (by omega) jn
  dsimp [a] at ri
  omega

variable {n m : ℕ}

def perm (x : Family n m) := toNatPerm x.val
def cap (m : ℕ) := (m+1)/2

theorem bounded (x : Family n m) (k : ℕ) : 0 ≤ H (perm x) k ∧ H (perm x) k ≤ cap m := by
  have av := (av_iff x.val).mpr x.property.1
  have jump (i : ℕ) (h : i+1 < n) : (perm x).f i ≤ (perm x).f (i+1) + m :=
    ((gap_iff x.val x.property.1).mpr x.property.2 i _ _ h
      (encode_match _ av i) (encode_match _ av (i+1))).1
  have := strip (perm x) av (ext_out (dual x.val)) jump k
  unfold cap
  omega

#print axioms bounded
end SecondTerm.Height

/-! ## Tree -/

open Filter Topology
noncomputable section
namespace SecondTerm.Height
open Encoding Counting Strip

def value (h i : ℕ) :=
  wave i (theta h 1) (2 / Real.sqrt (2*(h:ℝ)+3))
def factor (m : ℕ) := 4 * lam (cap m) 1

theorem vpos {i h : ℕ} (hi : i ≤ h) : 0 < value h i :=
  principal_pos h ⟨i,by omega⟩

theorem vnonneg {i h : ℕ} (hi : i ≤ h+1) : 0 ≤ value h i := by
  rcases eq_or_lt_of_le hi with rfl|u
  · unfold value
    rw [Nat.cast_add,Nat.cast_one,wave_top]
  · exact (vpos (by omega)).le

theorem fpos (m : ℕ) : 0 < factor m := by
  have p : 0 < lam (cap m) 1 := pow_pos (cos_pos (by omega) (by omega)) _
  unfold factor
  positivity

theorem fstrict (m : ℕ) : factor m < 4 := by
  obtain ⟨u,v⟩ := theta_range (h:=cap m) (a:=1) (by omega) (by omega)
  have p := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0:ℝ)) (by linarith : theta (cap m) 1 ≤ Real.pi) u
  rw [Real.cos_zero] at p
  have q := cos_pos (h:=cap m) (a:=1) (by omega) (by omega)
  unfold factor lam
  nlinarith

theorem recurrence (m i : ℕ) :
    value (cap m) (i+1) + value (cap m) i +
      (if i = 0 then 0 else value (cap m) (i-1) + value (cap m) i) =
    factor m * value (cap m) i := by
  have e := wave_step (i:ℝ) (theta (cap m) 1) (2 / Real.sqrt (2*((cap m):ℝ)+3))
  unfold factor lam value
  by_cases h : i = 0
  · subst i
    simp only [Nat.cast_zero,zero_sub,wave_bottom] at e
    simp only [↓reduceIte]
    rw [zero_add] at e
    linarith only [e]
  · simp only [h,↓reduceIte,Nat.cast_sub (by omega : 1 ≤ i),Nat.cast_add,Nat.cast_one]
    linarith only [e]

variable {n m : ℕ}
abbrev Node (n m : ℕ) := Finset (Family n m)
def bit (x : Family n m) (k : ℕ) := (p (perm x) k,q (perm x) k)
def child (S : Node n m) (k : ℕ) (a b : Bool) := S.filter (fun x => bit x k = (a,b))
def same (S : Node n m) (k : ℕ) :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ j < k, bit x j = bit y j

theorem split_card (S : Node n m) (k : ℕ) :
    S.card = (child S k true false).card + (child S k false false).card +
      ((child S k false true).card + (child S k true true).card) := by
  have h (x : Family n m) :
      (1:ℕ) = (if bit x k = (true,false) then 1 else 0) +
        (if bit x k = (false,false) then 1 else 0) +
        ((if bit x k = (false,true) then 1 else 0) + (if bit x k = (true,true) then 1 else 0)) := by
    rcases eq : bit x k with ⟨a,b⟩
    cases a <;> cases b <;> decide
  have t := Finset.sum_congr (s₁:=S) (s₂:=S) rfl (fun x _ => h x)
  simpa only [Finset.sum_add_distrib,← Finset.sum_filter, Finset.sum_const,smul_eq_mul,
    Nat.cast_id,mul_one,child] using t

theorem same_child {S : Node n m} {k : ℕ} (h : same S k) (a b : Bool) :
    same (child S k a b) (k+1) := by
  intro x hx y hy j hj
  obtain ⟨px,u⟩ := Finset.mem_filter.mp hx
  obtain ⟨py,v⟩ := Finset.mem_filter.mp hy
  rcases Nat.eq_or_lt_of_le (show j ≤ k by omega) with rfl|lt
  · exact u.trans v.symm
  · exact h x px y py j lt

theorem leaf {S : Node n m} (h : same S n) : S.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have e (i : ℕ) : bit x i = bit y i := by
    by_cases lt : i < n
    · exact h x hx y hy i lt
    have u := (encode x).property.1.1 i (by omega)
    have v := (encode y).property.1.1 i (by omega)
    exact Prod.ext (u.1.trans v.1.symm) (u.2.trans v.2.symm)
  apply Counting.inject
  exact Subtype.ext (Prod.ext (funext fun i => congrArg Prod.fst (e i))
    (funext fun i => congrArg Prod.snd (e i)))

theorem step_info {x : Family n m} {a b : Bool} {k : ℕ} (u : bit x k = (a,b)) :
    H (perm x) (k+1) = H (perm x) k + (if a then 1 else 0) - (if b then 1 else 0) ∧
    (b = true → 1 ≤ H (perm x) k) := by
  have ea : p (perm x) k = a := congrArg Prod.fst u
  have eb : q (perm x) k = b := congrArg Prod.snd u
  have w : count (q (perm x)) true (k+1) ≤ count (p (perm x)) true k := strict_cut _ _
  rw [step,eb] at w
  unfold H
  simp only [show ones = fun f i => count f true i by rfl,step,ea,eb]
  cases a <;> cases b <;> simp_all <;> omega



theorem prefix_bound (t k i : ℕ) (S : Node n m) (eq : k+t=n) (common : same S k)
    (ht : ∀ x ∈ S, H (perm x) k = (i:ℤ)) (cap_i : i ≤ cap m + 1) :
    (S.card:ℝ) * value (cap m) 0 ≤ factor m ^ t * value (cap m) i := by
  have pos := fpos m
  have v : 0 < value (cap m) 0 := vpos (Nat.zero_le _)
  induction t generalizing S i k with
  | zero =>
    by_cases e : S.Nonempty
    · obtain ⟨x,hx⟩ := e
      have ke : k = n := by omega
      subst k
      have z := closes (perm x) n (ext_out (dual x.val))
      have hi := ht x hx
      have i0 : i = 0 := by omega
      rw [i0,pow_zero]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast leaf common) v.le
    · simp only [Finset.not_nonempty_iff_eq_empty.mp e,Finset.card_empty,Nat.cast_zero,zero_mul]
      exact mul_nonneg (pow_nonneg pos.le _) (vnonneg cap_i)
  | succ t ih =>
    by_cases e : S.Nonempty
    case neg =>
      simp only [Finset.not_nonempty_iff_eq_empty.mp e,Finset.card_empty,Nat.cast_zero,zero_mul]
      exact mul_nonneg (pow_nonneg pos.le _) (vnonneg cap_i)
    obtain ⟨x,hx⟩ := e
    have li : i ≤ cap m := by
      have u := (bounded x k).2
      have r := ht x hx
      omega
    have ch (a b : Bool) (j : ℕ) (le : j ≤ cap m + 1)
        (calcj : (i:ℤ) + (if a then 1 else 0) - (if b then 1 else 0) = (j:ℤ)) :
        ((child S k a b).card:ℝ) * value (cap m) 0 ≤ factor m ^ t * value (cap m) j := by
      apply ih (k+1) j (child S k a b) (by omega) (same_child common a b) _ le
      intro y hy
      obtain ⟨py,by'⟩ := Finset.mem_filter.mp hy
      rw [(step_info by').1,ht y py,calcj]
    have up := ch true false (i+1) (by omega) (by simp)
    have stay := ch false false i (by omega) (by simp)
    have rest :
        (((child S k false true).card:ℝ) + (child S k true true).card) * value (cap m) 0 ≤
        factor m ^ t * (if i = 0 then 0 else value (cap m) (i-1) + value (cap m) i) := by
      by_cases low : i = 0
      · have empty (a : Bool) : child S k a true = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro y hy
          obtain ⟨p',e'⟩ := Finset.mem_filter.mp hy
          have h' := (step_info e').2 rfl
          have z' := ht y p'
          omega
        simp [low,empty]
      · have down := ch false true (i-1) (by omega) (by simp; omega)
        have flat := ch true true i (by omega) (by simp)
        simp only [low,↓reduceIte,add_mul,mul_add]
        exact add_le_add down flat
    rw [split_card S k,Nat.cast_add,Nat.cast_add,Nat.cast_add,pow_succ,mul_assoc,← recurrence,
      add_mul,add_mul,mul_add,mul_add]
    exact add_le_add (add_le_add up stay) rest

/-- Unconditional finite-n upper bound in terms of the actual permutation count. -/
theorem count_le (n m : ℕ) : (Growth.count n m:ℝ) ≤ factor m ^ n := by
  classical
  let _ := Fintype.ofFinite (Family n m)
  have h := prefix_bound (n:=n) (m:=m) n 0 0 Finset.univ (zero_add _)
    (fun _ _ _ _ _ h => False.elim (Nat.not_lt_zero _ h))
    (fun x _ => by simp [H,ones,indices]) (Nat.zero_le _)
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h
  exact le_of_mul_le_mul_right h (vpos (Nat.zero_le _))

theorem rate_le {ρ : ℕ → ℝ} (hr : Growth.Rate ρ) (m : ℕ) (hm : 0 < m) :
    ρ m ≤ factor m := by
  apply le_of_tendsto (hr m hm)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _) (count_le n m) (by positivity)).trans_eq
    (Transfer.root_pow (fpos _).le hn)

#print axioms count_le
#print axioms rate_le



theorem cap_angle :
    Tendsto (fun m : ℕ => (m:ℝ)*theta (cap m) 1) atTop (𝓝 Real.pi) := by
  have lim : Tendsto (fun m : ℕ => 4*Real.pi / (m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have aux : Tendsto (fun m : ℕ => Real.pi - (m:ℝ)*theta (cap m) 1) atTop (𝓝 0) := by
    have estimate (m : ℕ) (hm : 0 < m) :
        0 ≤ Real.pi - (m:ℝ)*theta (cap m) 1 ∧
        Real.pi - (m:ℝ)*theta (cap m) 1 ≤ 4*Real.pi / (m:ℝ) := by
      have a : (m:ℝ) ≤ 2*(cap m:ℝ) := by exact_mod_cast (show m ≤ 2*cap m by unfold cap; omega)
      have b : 2*(cap m:ℝ) ≤ m + 1 := by
        exact_mod_cast (show 2*cap m ≤ m+1 by unfold cap; omega)
      have p := Real.pi_pos
      have u : 0 < 2*(cap m:ℝ)+3 := by positivity
      unfold theta
      simp only [Nat.cast_one,one_mul]
      constructor
      · field_simp
        nlinarith only [p,mul_le_mul_of_nonneg_right a p.le]
      · field_simp
        nlinarith only [p,mul_le_mul_of_nonneg_right a p.le,
          mul_le_mul_of_nonneg_right b (show 0 ≤ (m:ℝ)*Real.pi by positivity)]
    exact squeeze_zero' ((eventually_gt_atTop 0).mono fun m h => (estimate m h).1)
      ((eventually_gt_atTop 0).mono fun m h => (estimate m h).2) lim
  simpa only [sub_sub_cancel,sub_zero] using aux.const_sub Real.pi

theorem gap_limit :
    Tendsto (fun m : ℕ => (m:ℝ)^2 * (4-factor m)) atTop (𝓝 (4*Real.pi^2)) := by
  have z : Tendsto (fun m : ℕ => theta (cap m) 1) atTop (𝓝 0) := by
    apply (cap_angle.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    exact mul_div_cancel_left₀ _ (by positivity)
  have s := (Real.continuous_sinc.tendsto 0).comp z
  rw [Real.sinc_zero] at s
  have e := ((cap_angle.mul s).pow 2).const_mul 4
  rw [mul_one] at e
  refine e.congr' (Eventually.of_forall fun m => ?_)
  simp only [Function.comp_apply]
  have u := (theta_range (h:=cap m) (a:=1) (by omega) (by omega)).1
  rw [Real.sinc_of_ne_zero u.ne',show (m:ℝ) * theta (cap m) 1 *
    (Real.sin (theta (cap m) 1) / theta (cap m) 1) = m * Real.sin (theta (cap m) 1)
      by field_simp,mul_pow,Real.sin_sq]
  unfold factor lam
  ring

/-- A closed conclusion about the original counting problem. -/
theorem rate_bound :
    ∃ ρ : ℕ → ℝ, Growth.Rate ρ ∧ (∀ m, 0 < m → ρ m ≤ factor m ∧ factor m < 4) ∧
      ∀ c : ℝ, c < 4 * Real.pi^2 → ∀ᶠ m : ℕ in atTop, c < (m:ℝ)^2 * (4-ρ m) := by
  obtain ⟨ρ,hr⟩ := RateProof.rate_exists
  refine ⟨ρ,hr,fun m hm => ⟨rate_le hr m hm,fstrict m⟩,?_⟩
  intro c hc
  filter_upwards [gap_limit.eventually (lt_mem_nhds hc),eventually_gt_atTop (0:ℕ)] with m h hm
  exact lt_of_lt_of_le h (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (rate_le hr m hm) 4) (sq_nonneg (m:ℝ)))

#print axioms rate_bound
#check rate_bound
end SecondTerm.Height
end
