import SecondTerm.Bounds

/-!
# Selected results for bounded jumps in 123-avoiding permutations

This standalone excerpt contains spectral weight asymptotics, finite strip
estimates and the strictness argument under its stated probabilistic hypotheses.
The definition at the end records the target of the complete development.
-/

/-! ## Weights -/

open Filter Topology
noncomputable section
namespace SecondTerm.Weights
open Strip

def width (h : ℕ) : ℝ := 2*(h:ℝ)+3
def edge (h : ℕ) := vec h 1 (Fin.last h)
def baseVal (m : ℕ) := Growth.eigen m ^ (m^2)
def scale (h : ℕ → ℕ) := Tendsto (fun m : ℕ => (m:ℝ) / width (h m)) atTop (𝓝 2)

theorem edge_eq (h : ℕ) :
    edge h = 2 / Real.sqrt (width h) * Real.sin (2 * theta h 1) := by
  have hw : (0:ℝ) < 2*(h:ℝ)+3 := by positivity
  have ht : (2*(h:ℝ)+1)*theta h 1 = Real.pi - 2*theta h 1 := by
    unfold theta
    simp only [Nat.cast_one,one_mul]
    field_simp
    ring
  unfold edge Strip.vec wave
  simp only [Fin.val_last,ht,Real.sin_pi_sub]
  rfl

variable {h : ℕ → ℕ}

theorem scale_angle (s : scale h) : Tendsto (fun m : ℕ => (m:ℝ)*theta (h m) 1)
    atTop (𝓝 (2 * Real.pi)) := by
  refine (s.mul_const Real.pi).congr' (Eventually.of_forall fun m => ?_)
  unfold width theta
  simp only [Nat.cast_one,one_mul]
  ring

theorem theta_zero (s : scale h) : Tendsto (fun m => theta (h m) 1) atTop (𝓝 0) := by
  refine ((scale_angle s).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  exact mul_div_cancel_left₀ _ (by positivity)

theorem edge_asymptotic (s : scale h) :
    Tendsto (fun m : ℕ => (m:ℝ) * Real.sqrt m * edge (h m)) atTop
      (𝓝 (8 * Real.sqrt 2 * Real.pi)) := by
  have t := (theta_zero s).const_mul 2
  rw [mul_zero] at t
  have nz : Tendsto (fun m => 2*theta (h m) 1) atTop (𝓝[≠] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨t,Eventually.of_forall fun m => ?_⟩
    change 2 * theta (h m) 1 ≠ 0
    unfold theta; positivity
  have deriv := (hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sin 0)).comp nz
  simp only [Function.comp_def,zero_add,Real.sin_zero,sub_zero,Real.cos_zero,smul_eq_mul] at deriv
  have x := (((scale_angle s).mul s.sqrt).mul deriv).const_mul 4
  rw [show 4 * (2*Real.pi * Real.sqrt 2 * 1) = 8*Real.sqrt 2*Real.pi by ring] at x
  apply x.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  rw [edge_eq,Real.sqrt_div (Nat.cast_nonneg _)]
  have hu : 0 < theta (h m) 1 := by unfold theta; positivity
  have hw : 0 < width (h m) := by unfold width; positivity
  field_simp
  ring

theorem log_lam (s : scale h) :
    Tendsto (fun m : ℕ => (m:ℝ)^2 * Real.log (lam (h m) 1)) atTop (𝓝 (-(4*Real.pi^2))) := by
  have err : Tendsto (fun m : ℕ => (m:ℝ)^2 * (Real.log (lam (h m) 1) + theta (h m) 1^2))
      atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    have lim := (((scale_angle s).pow 2).mul ((theta_zero s).pow 2)).const_mul 2
    simp only [ne_eq, OfNat.ofNat_ne_zero,not_false_eq_true, zero_pow, mul_zero] at lim
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ lim
    filter_upwards [(theta_zero s).abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by simp))] with m hm
    simp only [Function.comp_apply, abs_mul, abs_of_nonneg (sq_nonneg (m:ℝ))]
    exact (mul_le_mul_of_nonneg_left (Growth.log_cos_error (le_of_lt hm)) (sq_nonneg (m:ℝ))).trans_eq
      (by ring)
  have t := err.sub ((scale_angle s).pow 2)
  rw [show (0:ℝ) - (2*Real.pi)^2 = -(4*Real.pi^2) by ring] at t
  refine t.congr' (Eventually.of_forall fun m => ?_)
  ring

theorem base_limit : Tendsto baseVal atTop (𝓝 (Real.exp (-(4*Real.pi^2)))) := by
  have ct := Growth.remove_sqrt (y := fun m : ℕ => (m:ℝ)^2 * Real.log (Growth.eigen m)
    + 4*Real.pi^2) Growth.band_limit
  have h := (ct.sub_const (4*Real.pi^2)).rexp
  rw [zero_sub] at h
  have p := ((Real.continuous_cos.tendsto (0:ℝ)).comp Growth.angle_zero).pow 2
  simp only [Real.cos_zero,one_pow] at p
  apply h.congr'
  filter_upwards [p.eventually (lt_mem_nhds zero_lt_one)] with m hm
  have he : 0 < Growth.eigen m := hm
  unfold baseVal
  rw [add_sub_cancel_right,← Nat.cast_pow,Real.exp_nat_mul,Real.exp_log he]

#print axioms base_limit
#print axioms edge_asymptotic


theorem lam_pos (s : scale h) : ∀ᶠ m in atTop, 0 < lam (h m) 1 := by
  have a := ((Real.continuous_cos.tendsto (0:ℝ)).comp (theta_zero s)).pow 2
  simp only [Real.cos_zero,one_pow] at a
  exact a.eventually (lt_mem_nhds zero_lt_one)

theorem run_error (s : scale h) (l : ℕ → ℕ) (hl : ∀ᶠ m in atTop, l m ≤ m^2) :
    Tendsto (fun m : ℕ => (l m:ℝ) * (Real.log (lam (h m) 1) + 4*Real.pi^2 / (m:ℝ)^2))
      atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  have lim := ((log_lam s).add_const (4*Real.pi^2)).abs
  rw [neg_add_cancel,abs_zero] at lim
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ lim
  filter_upwards [hl,eventually_gt_atTop (0:ℕ)] with m hm hm'
  simp only [Function.comp_apply]
  rw [show (m:ℝ)^2 * Real.log (lam (h m) 1) + 4*Real.pi^2 =
    (m:ℝ)^2 * (Real.log (lam (h m) 1) + 4*Real.pi^2/(m:ℝ)^2) by field_simp]
  rw [abs_mul (l m:ℝ), abs_mul ((m:ℝ)^2),abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (sq_nonneg (m:ℝ))]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (abs_nonneg _)

theorem two_runs {k l r : ℕ → ℕ} (s : scale h) (t : scale k)
    (split : ∀ᶠ m in atTop, l m + r m + 1 = m^2) :
    Tendsto (fun m => lam (h m) 1 ^ l m * lam (k m) 1 ^ r m / baseVal m)
      atTop (𝓝 1) := by
  have l1 := run_error s l (split.mono fun _ h' => by omega)
  have l2 := run_error t r (split.mono fun _ h' => by omega)
  have l3 := tendsto_const_nhds (x := (4:ℝ)*Real.pi^2) |>.div_atTop
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have c := ((((l1.add l2).add l3).sub_const (4*Real.pi^2)).rexp).div base_limit
    (Real.exp_pos _).ne'
  rw [zero_add,zero_add,zero_sub,div_self (Real.exp_pos _).ne'] at c
  refine c.congr' ?_
  filter_upwards [split,lam_pos s,lam_pos t,eventually_gt_atTop (0:ℕ)] with m hm a b hm'
  have rel : (l m:ℝ) + (r m:ℝ) + 1 = (m:ℝ)^2 := by exact_mod_cast hm
  have eq : (l m:ℝ) * (Real.log (lam (h m) 1) + 4*Real.pi^2 / (m:ℝ)^2) +
      (r m:ℝ) * (Real.log (lam (k m) 1) + 4*Real.pi^2 / (m:ℝ)^2) +
      4*Real.pi^2/(m:ℝ)^2 - 4*Real.pi^2 =
      l m * Real.log (lam (h m) 1) + r m * Real.log (lam (k m) 1) := by
    have rel' : ((l m:ℝ) + (r m:ℝ) + 1) * (4*Real.pi^2 / (m:ℝ)^2) = 4*Real.pi^2 := by
      rw [rel]; field_simp
    linarith only [rel']
  simp only [Pi.div_apply, Function.comp_apply]
  rw [eq, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log a, Real.exp_log b]

def peak (h k l r : ℕ) := (1/4:ℝ) * lam h 1 ^ l * lam k 1 ^ r * edge h * edge k

/-- Holds for every sequence of first-peak times, including either boundary. -/
theorem peak_limit {k l r : ℕ → ℕ} (s : scale h) (t : scale k)
    (split : ∀ᶠ m in atTop, l m + r m + 1 = m^2) :
    Tendsto (fun m : ℕ => (m:ℝ)^3 * peak (h m) (k m) (l m) (r m) / baseVal m)
      atTop (𝓝 (32*Real.pi^2)) := by
  have lim := (((two_runs s t split).mul (edge_asymptotic s)).mul (edge_asymptotic t)).const_mul (1/4)
  rw [show 1 / 4 * (1 * (8 * Real.sqrt 2 * Real.pi) * (8 * Real.sqrt 2 * Real.pi)) =
    32 * Real.pi^2 by
        ring_nf
        rw [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
        ring] at lim
  refine lim.congr' (Eventually.of_forall fun m => ?_)
  unfold peak
  have z := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) m)
  ring_nf
  rw [z]
  ring

#print axioms peak_limit
end SecondTerm.Weights
end

/-! ## Tilt -/

open Matrix Filter Topology
noncomputable section
namespace SecondTerm.Tilt
open Strip Weights

theorem fiber_count {y : List Pitman.Letter} (hy : Pitman.legal y) :
    Nat.card {w : List Pitman.Letter // Pitman.code w = y} = (Pitman.height y).toNat + 1 := by
  have pos := Pitman.height_nonneg hy
  let f : {w : List Pitman.Letter // Pitman.code w = y} → Fin ((Pitman.height y).toNat + 1) :=
    fun w => ⟨(Pitman.peak w.val).toNat,by
      have h := (Pitman.code_spec w.val).1
      rw [w.property] at h
      have := Pitman.peak_bounds w.val
      omega⟩
  have inj : Function.Injective f := by
    intro v w hvw
    have e := congrArg Fin.val hvw
    change (Pitman.peak v.val).toNat = (Pitman.peak w.val).toNat at e
    have av := Pitman.peak_bounds v.val
    have aw := Pitman.peak_bounds w.val
    have eq : Pitman.peak v.val = Pitman.peak w.val := by omega
    apply Subtype.ext
    rw [← Pitman.recover v.val, ← Pitman.recover w.val, v.property,w.property,eq]
  have sur : Function.Surjective f := by
    intro a
    obtain ⟨e,g⟩ := Pitman.decode_spec y hy (a.val:Int) (by omega) (by omega)
    refine ⟨⟨_,e⟩,Fin.ext ?_⟩
    change (Pitman.peak (Pitman.decode y a.val)).toNat = a.val
    rw [g,Int.toNat_natCast]
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)).trans (Nat.card_fin _)

def tilt (h : ℕ) (i j : Fin (h+1)) := band h i j * Strip.vec h 1 j / (lam h 1 * Strip.vec h 1 i)

theorem lambda_pos (h : ℕ) : 0 < lam h 1 := pow_pos (cos_pos (by omega) (by omega)) _

theorem stochastic (h : ℕ) (i : Fin (h+1)) :
    (∀ j, 0 ≤ tilt h i j) ∧ (∑ j, tilt h i j) = 1 := by
  have p := lambda_pos h
  have q := principal_pos h i
  constructor
  · intro j
    have r := principal_pos h j
    unfold tilt
    have b : 0 ≤ band h i j := by
      unfold band
      rw [Matrix.of_apply]
      split_ifs <;> norm_num
    positivity
  · unfold tilt
    rw [← Finset.sum_div]
    change ((band h) *ᵥ Strip.vec h 1) i / _ = 1
    rw [Strip.eigen,Pi.smul_apply,smul_eq_mul,div_self (mul_pos p q).ne']

/-- Each allowed marked step carries a factor 1/4 before tilting. -/
def marked {h : ℕ} (i j : Fin (h+1)) :=
  Strip.vec h 1 j / (4 * lam h 1 * Strip.vec h 1 i)

theorem telescope {h : ℕ} (x : ℕ → Fin (h+1)) (n : ℕ) :
    (∏ t ∈ Finset.range n, marked (x t) (x (t+1))) =
      Strip.vec h 1 (x n) / ((4*lam h 1)^n * Strip.vec h 1 (x 0)) := by
  have a := lambda_pos h
  have b := principal_pos h (x 0)
  induction n with
  | zero => simp [b.ne']
  | succ n ih =>
    have c := principal_pos h (x n)
    rw [Finset.prod_range_succ,ih,pow_succ]
    unfold marked
    field_simp

def density (h n d : ℕ) :=
  Real.sin (((d:ℝ)+1)*(2*theta h 1)) /
    (((d:ℝ)+1)*Real.sin (2*theta h 1)) / (lam h 1)^n

theorem edge_shift (h : ℕ) (i : Fin (h+1)) :
    Strip.vec h 1 i = 2 / Real.sqrt (width h) *
      Real.sin ((((h-i.val:ℕ):ℝ)+1)*(2*theta h 1)) := by
  have r : 0 < 2*(h:ℝ)+3 := by positivity
  rw [Nat.cast_sub (show i.val ≤ h by omega)]
  have e : (2*(i.val:ℝ)+1)*theta h 1 = Real.pi -
      ((h:ℝ)-i.val+1)*(2*theta h 1) := by
    unfold theta
    simp only [Nat.cast_one,one_mul]
    field_simp
    ring
  unfold Strip.vec wave
  rw [e,Real.sin_pi_sub]
  rfl

theorem formula {h : ℕ} (x : ℕ → Fin (h+1)) (start : x 0 = Fin.last h) (n : ℕ) :
    (∏ t ∈ Finset.range n, marked (x t) (x (t+1))) /
    ((((h-(x n).val:ℕ):ℝ)+1)/4^n) = density h n (h-(x n).val) := by
  have a := lambda_pos h
  have b : 0 < width h := by unfold width; positivity
  have c : 0 < Real.sin (2 * theta h 1) := by
    obtain ⟨u,v⟩ := theta_range (h:=h) (a:=1) (by omega) (by omega)
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [telescope,start,edge_shift,show Strip.vec h 1 (Fin.last h) = edge h by rfl,edge_eq,mul_pow]
  unfold density
  field_simp

#print axioms fiber_count
#print axioms formula


theorem sin_multiple (a : ℕ) (x : ℝ) :
    |Real.sin (a*x)| ≤ (a:ℝ) * |Real.sin x| := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Real.sin_add,add_mul,one_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))

theorem density_bound {m h n : ℕ} (d : ℕ) (hn : n ≤ m^2) :
    |density h n d| ≤ 1 / lam h 1 ^ (m^2) := by
  have u := lambda_pos h
  have v : 0 < Real.sin (2*theta h 1) := by
    obtain ⟨a,b⟩ := theta_range (h:=h) (a:=1) (by omega) (by omega)
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have t : lam h 1 ≤ 1 := by
    unfold lam
    nlinarith [Real.sin_sq_add_cos_sq (theta h 1)]
  unfold density
  rw [abs_div,abs_of_pos (pow_pos u _)]
  apply le_trans _ (div_le_div_of_nonneg_left zero_le_one (pow_pos u _) (pow_le_pow_of_le_one u.le t hn))
  apply div_le_div_of_nonneg_right _ (pow_pos u _).le
  rw [abs_div,abs_of_pos (show 0 < ((d:ℝ)+1)*Real.sin (2*theta h 1) by positivity),
    div_le_iff₀ (by positivity),one_mul]
  simpa only [Nat.cast_succ,abs_of_pos v] using sin_multiple (d+1) (2*theta h 1)

variable {h : ℕ → ℕ}

theorem powers {n : ℕ → ℕ} {c : ℝ} (s : scale h)
    (t : Tendsto (fun m : ℕ => (n m:ℝ) / (m:ℝ)^2) atTop (𝓝 c)) :
    Tendsto (fun m => lam (h m) 1 ^ n m) atTop (𝓝 (Real.exp (c * (-(4*Real.pi^2))))) := by
  refine ((t.mul (log_lam s)).rexp).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  rw [show ((n m:ℝ) / (m:ℝ)^2) * ((m:ℝ)^2 * Real.log (lam (h m) 1)) =
    n m * Real.log (lam (h m) 1) by field_simp,Real.exp_nat_mul,Real.exp_log (lambda_pos _)]

theorem uniform (s : scale h) :
    ∃ C : ℝ, ∀ m n d : ℕ, n ≤ m^2 → |density (h m) n d| ≤ C := by
  have u : Tendsto (fun m : ℕ => ((m^2:ℕ):ℝ)/(m:ℝ)^2) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    rw [Nat.cast_pow,div_self (by positivity)]
  have r := tendsto_const_nhds (x:=(1:ℝ)) |>.div (powers (n:=fun m => m^2) s u) (Real.exp_pos _).ne'
  obtain ⟨C,hC⟩ := r.bddAbove_range
  exact ⟨C, fun m n d hn => (density_bound d hn).trans (hC (Set.mem_range_self m))⟩

theorem density_limit {d n : ℕ → ℕ} (s : scale h)
    (ht : Tendsto (fun m : ℕ => (n m:ℝ)/(m:ℝ)^2) atTop (𝓝 0))
    (hd : Tendsto (fun m : ℕ => (d m:ℝ)/(m:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun m => density (h m) (n m) (d m)) atTop (𝓝 1) := by
  have u := powers s ht
  rw [zero_mul, Real.exp_zero] at u
  have x := (theta_zero s).const_mul 2
  rw [mul_zero] at x
  have y : Tendsto (fun m => ((d m:ℝ)+1)*(2*theta (h m) 1)) atTop (𝓝 0) := by
    have z := ((hd.mul (scale_angle s)).const_mul 2).add x
    rw [zero_mul,mul_zero,zero_add] at z
    apply z.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    field_simp
  have xx := (Real.continuous_sinc.tendsto 0).comp x
  have yy := (Real.continuous_sinc.tendsto 0).comp y
  rw [Real.sinc_zero] at xx yy
  have r := (yy.div xx one_ne_zero).div u one_ne_zero
  rw [div_one,div_one] at r
  refine r.congr' (Eventually.of_forall fun m => ?_)
  simp only [Pi.div_apply,Function.comp_apply,density]
  have a : 0 < theta (h m) 1 := (theta_range (by omega) (by omega)).1
  rw [Real.sinc_of_ne_zero (by positivity),Real.sinc_of_ne_zero (by positivity)]
  have b : 0 < Real.sin (2*theta (h m) 1) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by have p := (theta_range (h:=h m) (a:=1) (by omega) (by omega)).2; linarith)
  have c := lambda_pos (h m)
  field_simp

#print axioms uniform
#print axioms density_limit
end SecondTerm.Tilt
end

/-! ## Sign -/

open Filter MeasureTheory ProbabilityTheory
noncomputable section
namespace SecondTerm.Sign

abbrev Path := ℝ → ℝ

def reflect (g : Path) (t : ℝ) :=
  2 * sSup (g '' Set.uIcc 0 t) - g t

def plus (r b : Path) (t : ℝ) := - r t - r (t+1) + b (t+1) - b t
def minus (r b : Path) (t : ℝ) := - r t - r (t-1) + b (t-1) - b t
def top (a : Path) := ⨆ t, a t
def bounded (a : Path) := BddAbove (Set.range a)
def joint (r b : Path) := top (fun t => plus r b t + minus r b t)
def W (r b : Path) := joint r b / 2
def hat (t : ℝ) := max (1-|t-1|) 0
def kick (b : Path) (x : ℝ) (t : ℝ) := b t + x * hat t
def cost (r b : Path) := joint r b - plus r b 0 - minus r b 2

theorem hat_diff (t : ℝ) : hat (t+1) + hat (t-1) - 2*hat t ≤ 1 := by
  have hn : 0 ≤ hat t := le_max_right _ _
  have h₁ (s : ℝ) : hat s ≤ 1 := max_le (by linarith [abs_nonneg (s-1)]) zero_le_one
  by_cases h : t ≤ 1
  · have he : hat (t-1) = 0 := max_eq_right (by linarith [neg_le_abs (t-1-1)])
    linarith [h₁ (t+1)]
  · have he : hat (t+1) = 0 := max_eq_right (by linarith [le_abs_self (t+1-1)])
    linarith [h₁ (t-1)]

theorem joint_le {r b : Path} (hp : bounded (plus r b)) (hm : bounded (minus r b)) :
    joint r b ≤ top (plus r b) + top (minus r b) := by
  exact ciSup_le fun t => add_le_add (le_ciSup hp t) (le_ciSup hm t)

theorem kick_gap (r b : Path) (x : ℝ) (hx : 0 < x)
    (hb : bounded (fun t => plus r b t + minus r b t))
    (hp : bounded (plus r (kick b x))) (hm : bounded (minus r (kick b x))) :
    x - cost r b ≤
      top (plus r (kick b x)) + top (minus r (kick b x)) - joint r (kick b x) := by
  have h : joint r (kick b x) ≤ joint r b + x := by
    apply ciSup_le
    intro t
    have h₀ : plus r b t + minus r b t ≤ joint r b := le_ciSup hb t
    have h₁ := mul_le_mul_of_nonneg_left (hat_diff t) hx.le
    unfold plus minus kick at *
    linarith only [h₀,h₁]
  have hp₀ : plus r (kick b x) 0 ≤ top (plus r (kick b x)) := le_ciSup hp 0
  have hm₂ : minus r (kick b x) 2 ≤ top (minus r (kick b x)) := le_ciSup hm 2
  have p₀ : plus r (kick b x) 0 = plus r b 0 + x := by
    norm_num [plus,kick,hat]
    ring
  have m₂ : minus r (kick b x) 2 = minus r b 2 + x := by
    norm_num [minus,kick,hat]
    ring
  rw [p₀] at hp₀
  rw [m₂] at hm₂
  unfold cost
  linarith only [h,hp₀,hm₂]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem cross_positive {c x : Ω → ℝ}
    (ind : IndepFun c x μ) (tail : ∀ n : ℕ, 0 < μ {ω | (n:ℝ) < x ω}) :
    ¬ ∀ᵐ ω ∂μ, ¬(0 < x ω ∧ c ω < x ω) := by
  intro no
  have h (n : ℕ) : ∀ᵐ ω ∂μ, ¬(c ω < (n:ℝ)) := by
    have he : μ (c ⁻¹' Set.Iio (n:ℝ) ∩ x ⁻¹' Set.Ioi (n:ℝ)) = 0 := by
      apply measure_mono_null _ (ae_iff.mp no)
      intro ω hω
      change c ω < (n:ℝ) ∧ (n:ℝ) < x ω at hω
      exact fun u => u ⟨lt_of_le_of_lt (Nat.cast_nonneg n) hω.2,lt_trans hω.1 hω.2⟩
    rw [ind.measure_inter_preimage_eq_mul _ _ measurableSet_Iio measurableSet_Ioi] at he
    have t : μ (x ⁻¹' Set.Ioi (n:ℝ)) ≠ 0 := (tail n).ne'
    have q := (mul_eq_zero.mp he).resolve_right t
    rw [ae_iff]
    exact measure_mono_null (fun ω hω => show c ω < n from not_not.mp hω) q
  have allh : ∀ᵐ ω ∂μ, ∀ n : ℕ, ¬ (c ω < (n:ℝ)) := ae_all_iff.mpr h
  obtain ⟨ω,hω⟩ := allh.exists
  obtain ⟨n,hn⟩ := exists_nat_gt (c ω)
  exact hω n hn

def beta (μ : Measure Ω) (r b : Ω → Path) := -∫ ω, W (r ω) (b ω) ∂μ

/-- The strictness step of Section 8, conditional on the stochastic inputs.
The residual cost must be independent of the scalar Gaussian coordinate.
The sign itself is deduced here. The two marginal means and integrability are inputs. -/
theorem beta_positive (r b b₀ : Ω → Path) (x : Ω → ℝ)
    (rep : ∀ᵐ ω ∂μ, b ω = kick (b₀ ω) (x ω))
    (ind : IndepFun (fun ω => cost (r ω) (b₀ ω)) x μ)
    (tail : ∀ n : ℕ, 0 < μ {ω | (n:ℝ) < x ω})
    (hb : ∀ᵐ ω ∂μ, bounded (fun t => plus (r ω) (b₀ ω) t + minus (r ω) (b₀ ω) t))
    (hp : ∀ᵐ ω ∂μ, bounded (plus (r ω) (b ω)))
    (hm : ∀ᵐ ω ∂μ, bounded (minus (r ω) (b ω)))
    (ip : Integrable (fun ω => top (plus (r ω) (b ω))) μ)
    (im : Integrable (fun ω => top (minus (r ω) (b ω))) μ)
    (iw : Integrable (fun ω => W (r ω) (b ω)) μ)
    (ep : (∫ ω, top (plus (r ω) (b ω)) ∂μ) ≤ 0)
    (em : (∫ ω, top (minus (r ω) (b ω)) ∂μ) ≤ 0) : 0 < beta μ r b := by
  let gap (ω : Ω) := top (plus (r ω) (b ω)) + top (minus (r ω) (b ω)) -
    2 * W (r ω) (b ω)
  have pos : 0 ≤ᵐ[μ] gap := by
    filter_upwards [hp,hm] with ω a d
    change 0 ≤ gap ω
    unfold gap W
    linarith only [joint_le a d]
  have ig : Integrable gap μ := (ip.add im).sub (iw.const_mul 2)
  have ne : ¬ gap =ᵐ[μ] 0 := by
    intro ze
    apply cross_positive ind tail
    filter_upwards [rep,hb,hp,hm,ze] with ω he u v w z
    intro pair
    change gap ω = 0 at z
    unfold gap W at z
    rw [he] at v w z
    have h := kick_gap (r ω) (b₀ ω) (x ω) pair.1 u v w
    linarith only [z,h,pair.2]
  have h : 0 < ∫ ω, gap ω ∂μ :=
    lt_of_le_of_ne (integral_nonneg_of_ae pos)
      (Ne.symm (fun k => ne ((integral_eq_zero_iff_of_nonneg_ae pos ig).mp k)))
  unfold gap at h
  have hpmi : Integrable (fun ω => top (plus (r ω) (b ω)) + top (minus (r ω) (b ω))) μ := ip.add im
  rw [integral_sub hpmi (iw.const_mul 2),integral_add ip im,integral_const_mul] at h
  unfold beta
  linarith only [ep,em,h]

#print axioms kick_gap
#print axioms beta_positive
end SecondTerm.Sign
end

/-! ## The statement of the main theorem -/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
noncomputable section
namespace SecondTerm
open Growth Sign

def TwoSided {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (x : Ω → Sign.Path) : Prop :=
  IsBrownianReal (fun t ω => x ω (t:ℝ)) μ ∧
  IsBrownianReal (fun t ω => x ω (-(t:ℝ))) μ ∧
  IndepFun (fun ω (t : NNReal) => x ω t) (fun ω (t : NNReal) => x ω (-(t:ℝ))) μ

def Functional {Ω : Type} (b g : Ω → Sign.Path) : Ω → ℝ :=
  fun ω => Sign.W (Sign.reflect (g ω)) (b ω)

def ModelValue (β : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (b g : Ω → Sign.Path),
    IsProbabilityMeasure μ ∧ TwoSided μ b ∧ TwoSided μ g ∧ IndepFun b g μ ∧
    Integrable (Functional b g) μ ∧ β = - ∫ ω, Functional b g ω ∂μ

/-- Statement only in this excerpt. The full verification log records the witness. -/
def MainClaim : Prop :=
  ∃ ρ : ℕ → ℝ, Rate ρ ∧ ∃ β : ℝ, ModelValue β ∧ 0 < β ∧ Expansion ρ β

end SecondTerm
end
