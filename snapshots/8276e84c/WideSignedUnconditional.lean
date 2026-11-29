import Mathlib
import Conjectures.Goldbach.FrontierGrhMediumZones
import Conjectures.Goldbach.SelbergSharpLargeSieve
import Conjectures.Goldbach.B13BilateralVaughanReduction
import Conjectures.Goldbach.FrontierSkirtPolylogModuli

open Filter Finset MeasureTheory
open scoped Interval Topology Classical

/- Cell integration and the square comparison below adapt FrontierGrhMediumZones.
The window estimate uses a separate length for each reduced denominator. -/
namespace GoldbachWideEnergy

open GoldbachFourthMoment (phase primeSum primeWeight)
open GoldbachGRHBudget (narrow cutoff width)
open GoldbachGRHArcs (cap centers cell)
open GoldbachGRHModel (model model_continuous)
open GoldbachGRHApproximation (integrand signedModel)

noncomputable def mass (n : ℕ) : ℝ :=
  ∑ i ∈ centers (cutoff n), ∫ t in cell n (narrow n) (width n) i,
    ‖primeSum n t - model n i t‖ ^ 2

noncomputable def band (n : ℕ) : ℂ :=
  ∫ t in (0:ℝ)..1, (cap n (cutoff n) (width n) \ cap n (narrow n) (narrow n)).indicator
    (integrand n) t

theorem prime_energy (n : ℕ) (hn : 2 ≤ n) :
    (∫ t in (0:ℝ)..1, ‖primeSum n t‖^2) ≤ 3 * n * (1 + Real.log n) := by
  change (∫ t in (0:ℝ)..1, ‖GoldbachWindow.poly (n+1) (fun k => (primeWeight k:ℂ)) t‖^2) ≤ _
  rw [GoldbachWindow.parseval]
  have hlog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hsum : (∑ k ∈ range (n+1), primeWeight k) = Chebyshev.theta (n:ℝ) := by
    rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, Finset.sum_filter]
    congr 1
    ext k
    simp
  calc
    _ ≤ ∑ k ∈ range (n+1), primeWeight k * Real.log n := by
      apply Finset.sum_le_sum
      intro k hk
      by_cases hp : k.Prime
      · have hk₀ : 0 ≤ Real.log (k:ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
        have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
        simp only [primeWeight, ite_eq_left hp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk₀, sq]
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hp.pos)
          (by exact_mod_cast hkn)) hk₀
      · simp [primeWeight, hp]
    _ = Chebyshev.theta (n:ℝ) * Real.log n := by rw [← Finset.sum_mul, hsum]
    _ ≤ (Real.log 4 * n) * Real.log n :=
        mul_le_mul_of_nonneg_right (Chebyshev.theta_le_log4_mul_x (by positivity)) hlog
    _ ≤ 3 * n * (1 + Real.log n) := by
      have h4 : Real.log 4 ≤ 3 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
      gcongr; linarith

theorem band_error (n : ℕ) (hQU : narrow n ≤ cutoff n) (hQH : narrow n ≤ width n)
    (hb : 2 * width n * cutoff n < n) {η : ℝ} (hη : 0 < η) :
    ‖band n - signedModel n‖ ≤ (1 + 1/η) * mass n +
      η * (∫ t in (0:ℝ)..1, ‖primeSum n t‖^2) := by
  let osc (t : ℝ) := phase (-(n:ℝ)*t)
  have hOsc : Continuous osc := by unfold osc phase; fun_prop
  have hS : Continuous (primeSum n) := by unfold primeSum phase; fun_prop
  have hF : Continuous (integrand n) := (hS.pow 2).mul hOsc
  rw [band, GoldbachGRHArcs.integrate_difference_eq_sum hQU hQH hb _ hF,
    signedModel, ← Finset.sum_sub_distrib]
  have hsplit (i : ℕ × ℕ) :
      (∫ t in cell n (narrow n) (width n) i, integrand n t) -
        (∫ t in cell n (narrow n) (width n) i, model n i t ^ 2 * osc t) =
      ∫ t in cell n (narrow n) (width n) i, (primeSum n t ^ 2 - model n i t ^ 2) * osc t := by
    have hpart : cell n (narrow n) (width n) i ⊆ Set.Ioc (0:ℝ) 1 := Set.inter_subset_right
    have h₁ : IntegrableOn (integrand n) (cell n (narrow n) (width n) i) volume :=
      (hF.intervalIntegrable 0 1).1.mono_set hpart
    have hm : Continuous (fun t => model n i t ^ 2 * osc t) :=
      ((model_continuous n i).pow 2).mul hOsc
    rw [← integral_sub h₁ ((hm.intervalIntegrable 0 1).1.mono_set hpart)]
    simp [integrand, osc, sub_mul]
  dsimp only [osc] at hsplit
  simp_rw [hsplit]
  exact (norm_sum_le _ _).trans (GoldbachGRHWindowEnergy.sum_setIntegral_square_difference_le
    (centers (cutoff n)) (cell n (narrow n) (width n))
    (fun i _ => GoldbachGRHArcs.measurable_cell _ _ _ i)
    (fun _ _ => Set.inter_subset_right) (GoldbachGRHArcs.cell_disjoint hb)
    (primeSum n) (model n) osc hS (fun i _ => model_continuous n i) hOsc
    (fun t => le_of_eq (Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (-(n:ℝ)*t)))) hη)

open GoldbachGRHArcs (center radius)
open GoldbachGRHAnalytic (errorCoeff)
open GoldbachWindow (moving poly)

noncomputable def length (n q : ℕ) := q * n / (6 * width n)

noncomputable def row (n : ℕ) (i : ℕ × ℕ) : ℝ :=
  if hi : i.1 = 0 then 0 else
    letI : NeZero i.1 := ⟨hi⟩
    let h := length n i.1
    (4 / (h:ℝ)^2) * ∑ m ∈ range (n+1+h),
      ‖moving (n+1) h (errorCoeff (i.2 : ZMod i.1)) m‖^2

noncomputable def finiteMass (n : ℕ) : ℝ := ∑ i ∈ centers (cutoff n), row n i

theorem mass_le_finite (n : ℕ) (hn : 0 < n) (hH : 0 < width n)
    (hcost : 6 * width n ≤ n) : mass n ≤ finiteMass n := by
  apply sum_le_sum
  rintro ⟨q,a⟩ hi
  obtain ⟨hq,ha⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hi).1
  have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
  have hcop : a.Coprime q := (GoldbachGRHArcs.mem_centers.mp hi).2.2.2
  have hq0 : q ≠ 0 := by omega
  let : NeZero q := ⟨hq0⟩
  let δ := radius n (width n) q
  let h := length n q
  have hd : 0 ≤ δ := by dsimp [δ, radius]; positivity
  have hh : 0 < h := by
    apply Nat.div_pos
    · exact hcost.trans (Nat.le_mul_of_pos_left n hq1)
    · omega
  have hbw : 6 * h * width n ≤ q * n := by
    calc
      _ = h * (6 * width n) := by ring
      _ ≤ _ := Nat.div_mul_le_self _ _
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq1
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hwidth : 6 * (h:ℝ) * δ ≤ 1 := by
    dsimp only [δ,radius]
    rw [← mul_div_assoc, div_le_iff₀ (mul_pos hqR hnR), one_mul]
    exact_mod_cast hbw
  let G (b : ℝ) := ‖poly (n+1) (errorCoeff (a:ZMod q)) b‖^2
  have hc : Continuous G := by unfold G poly phase; fun_prop
  have ht (t : ℝ) : G (t-center (q,a)) = ‖primeSum n t - model n (q,a) t‖^2 := by
    unfold G
    rw [GoldbachGRHAnalytic.shifted_error_eq,
      GoldbachGRHWindow.additiveModel_eq_moebius _ ((ZMod.isUnit_iff_coprime a q).2 hcop)]
    have hshift : (a:ℝ)/q + (t-center (q,a)) = t := by unfold center; ring
    rw [hshift]; rfl
  have hcell := GoldbachGRHArcTransport.cell_l2_le n (narrow n) (width n) (q,a) G hc
    (fun t => by unfold G; positivity)
  simp_rw [ht] at hcell
  have hwindow := GoldbachWindow.low_frequency_le (n+1) h (errorCoeff (a:ZMod q)) δ hh hd hwidth
  change (h:ℝ)^2 / 4 * (∫ t in (-δ)..δ, G t) ≤ _ at hwindow
  rw [row, dite_eq_right hq0]
  change _ ≤ 4 / (h:ℝ)^2 * _
  apply hcell.trans
  have hhR : 0 < (h:ℝ) := by exact_mod_cast hh
  change (∫ t in (-δ)..δ, G t) ≤ 4 / (h:ℝ)^2 * ∑ m ∈ range (n+1+h),
    ‖moving (n+1) h (errorCoeff (a:ZMod q)) m‖^2
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀' (by positivity : 0 < (h:ℝ)^2)).2
  linarith only [hwindow]

theorem of_energy
    (hm : ∀ d : ℝ, 0 < d → ∀ᶠ n : ℕ in atTop, Even n →
      mass n * (1 + Real.log n) ≤ d * n) :
    let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let f := fun (n : ℕ) (t : ℝ) => (S n w t)^2*E (-(n:ℝ)*t); let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let lowWideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let lowPart := fun n : ℕ => lowWideArcs n \ arcs n; let remainder := fun n : ℕ => (wideArcs n \ arcs n) \ lowPart n; let inner := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n : ℝ) * (n : ℝ)^(1/6 : ℝ) / ((q:ℝ)*(n:ℝ))}; let J := fun (n : ℕ) (A : Set ℝ) => (intervalIntegral (fun t => A.indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume).re; let floor := fun (A : ℕ → Set ℝ) => ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n:ℝ)) ≤ J n (A n); floor (fun n => wideArcs n \ arcs n) := by
  change ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n ≥ N, Even n → -(e * (n:ℝ)) ≤ (band n).re
  intro e he
  let a : ℝ := min e 1 / 12
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by dsimp [a]; linarith [min_le_right e (1:ℝ)]
  have hae : 12*a ≤ e := by dsimp [a]; linarith [min_le_left e (1:ℝ)]
  apply eventually_atTop.mp
  filter_upwards [GoldbachGRHBudget.eventual_geometry, hm (a^2) (sq_pos_of_pos ha),
    GoldbachGRHConcreteFloor.eventually_model_floor (e/2) (by positivity)] with n hg hm' hmodel
  intro hnE
  obtain ⟨hn,hQ,hQU,_,_,hb⟩ := hg
  let L : ℝ := 1 + Real.log n
  have hL : 1 ≤ L := by
    dsimp [L]; linarith [Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega) : (1:ℝ) ≤ n)]
  have hL₀ : 0 < L := by linarith
  have hm₂ : mass n ≤ a^2 * n / L := (le_div_iff₀ hL₀).2 (hm' hnE)
  have hη : 0 < a/L := div_pos ha hL₀
  have herr := band_error n hQU (hQU.trans (GoldbachGRHBudget.width_ge_cutoff n hQ)) hb hη
  have hp := prime_energy n hn
  change _ ≤ 3 * (n:ℝ) * L at hp
  have hbound : ‖band n - signedModel n‖ ≤ (a^2 + 4*a) * n := calc
    _ ≤ (1 + 1/(a/L)) * (a^2 * n / L) + (a/L) * (3*n*L) :=
      herr.trans (add_le_add (mul_le_mul_of_nonneg_left hm₂ (by positivity))
        (mul_le_mul_of_nonneg_left hp hη.le))
    _ = (a^2 * n)/L + (4*a)*n := by field_simp; ring
    _ ≤ (a^2 * n) + (4*a)*n := add_le_add (div_le_self (by positivity : 0 ≤ a^2 * (n:ℝ)) hL) le_rfl
    _ = _ := by ring
  have hco : a^2 + 4*a ≤ e/2 := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha1)]
  have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans
    (hbound.trans (mul_le_mul_of_nonneg_right hco (Nat.cast_nonneg n))))).1
  rw [Complex.sub_re] at hre
  have hmod : -(e/2) * (n:ℝ) ≤ (signedModel n).re := hmodel hnE
  linarith

theorem of_finite_mass
    (h : ∀ d : ℝ, 0 < d → ∀ᶠ n : ℕ in atTop, Even n →
      finiteMass n * (1 + Real.log n) ≤ d * n) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n ≥ N, Even n → -(e * (n:ℝ)) ≤ (band n).re := by
  apply of_energy
  intro d hd
  filter_upwards [GoldbachGRHBudget.eventual_geometry, h d hd] with n hg hh
  intro he
  obtain ⟨hn, hQ, hQU, _, hHn, _⟩ := hg
  have hH := GoldbachGRHBudget.width_ge_cutoff n hQ
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hL : 0 ≤ 1 + Real.log (n:ℝ) := by linarith [Real.log_nonneg hn']
  exact (mul_le_mul_of_nonneg_right (mass_le_finite n (by omega) (by omega) (by omega)) hL).trans
    (hh he)

/- Local comparison with the squared error on a wider rational arc.
A frequency shift acts on both the prime polynomial and its principal model. -/
namespace SmoothTransfer

noncomputable def residual (Y : ℕ) (b : ℕ → ℂ) (i : ℕ × ℕ) (v : ℝ) : ℂ :=
  ∑ k ∈ range (Y+1), b k *
    ((primeWeight k : ℂ) * phase ((k:ℝ)*(center i+v)) -
     ((ArithmeticFunction.moebius i.1 : ℂ) / (i.1.totient : ℂ)) * phase ((k:ℝ)*v))

theorem residual_one (n : ℕ) (i : ℕ × ℕ) (t : ℝ) :
    residual n (fun _ => 1) i (t-center i) = primeSum n t - model n i t := by
  simp only [residual, one_mul, add_sub_cancel, Finset.sum_sub_distrib, primeSum,
    model, GoldbachGRHKernel.kernel, poly, ← Finset.mul_sum]

noncomputable def mask {ι : Type*} (s : Finset ι) (c : ι → ℂ) (u : ι → ℝ) (k : ℕ) : ℂ :=
  ∑ j ∈ s, c j * phase ((k:ℝ)*u j)

theorem residual_modulation {ι : Type*} (s : Finset ι) (c : ι → ℂ) (u : ι → ℝ)
    (Y : ℕ) (b : ℕ → ℂ) (i : ℕ × ℕ) (v : ℝ) :
    residual Y (fun k => b k * mask s c u k) i v =
      ∑ j ∈ s, c j * residual Y b i (v+u j) := by
  simp only [residual, mask, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [← add_assoc (center i) v (u j), mul_add (k:ℝ) (center i+v), mul_add (k:ℝ) v,
      GoldbachFourthMoment.phase_add, GoldbachFourthMoment.phase_add]
  ring

theorem weighted_sq {ι : Type*} (s : Finset ι) (c v : ι → ℂ) :
    ‖∑ j ∈ s, c j * v j‖ ^ 2 ≤
      (∑ j ∈ s, ‖c j‖) * ∑ j ∈ s, ‖c j‖ * ‖v j‖^2 := by
  have h := norm_sum_le s (fun j => c j * v j)
  simp only [norm_mul] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun _ _ => norm_nonneg _) (fun _ _ => by positivity)
  intro j _
  exact le_of_eq (by ring)

theorem interval_window {ι : Type*} (F : ℝ → ℂ) (hcF : Continuous F)
    (s : Finset ι) (c : ι → ℂ) (u : ι → ℝ)
    {r R : ℝ} (hr : 0 ≤ r) (hfit : ∀ j ∈ s, |u j| + r ≤ R) :
    (∫ x in (-r)..r, ‖∑ j ∈ s, c j * F (x+u j)‖^2) ≤
      (∑ j ∈ s, ‖c j‖)^2 * ∫ x in (-R)..R, ‖F x‖^2 := by
  let C := ∑ j ∈ s, ‖c j‖
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  let G (j : ι) (x : ℝ) := ‖c j‖ * ‖F (x+u j)‖^2
  have hG (j : ι) : Continuous (G j) := by unfold G; fun_prop
  have hpoint (x : ℝ) := weighted_sq s c (fun j => F (x+u j))
  have hsub (j : ι) (hj : j ∈ s) :
      (∫ x in (-r)..r, ‖F (x+u j)‖^2) ≤ ∫ x in (-R)..R, ‖F x‖^2 := by
    rw [intervalIntegral.integral_comp_add_right (fun x => ‖F x‖^2)]
    have ha := hfit j hj
    apply intervalIntegral.integral_mono_interval (by linarith [neg_abs_le (u j)])
      (by linarith) (by linarith [le_abs_self (u j)])
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) ((hcF.norm.pow 2).intervalIntegrable _ _)
  calc
    _ ≤ ∫ x in (-r)..r, C * ∑ j ∈ s, G j x := by
      apply intervalIntegral.integral_mono_on (by linarith)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      exact fun x _ => hpoint x
    _ = C * ∑ j ∈ s, ‖c j‖ * ∫ x in (-r)..r, ‖F (x+u j)‖^2 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum (fun j _ => (hG j).intervalIntegrable _ _)]
      simp only [G, intervalIntegral.integral_const_mul]
    _ ≤ C * ∑ j ∈ s, ‖c j‖ * ∫ x in (-R)..R, ‖F x‖^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (hsub j hj) (norm_nonneg _)) hC
    _ = _ := by rw [← Finset.sum_mul, sq, mul_assoc]

theorem cell_window {ι : Type*} (s : Finset ι) (c : ι → ℂ) (u : ι → ℝ)
    (n Y : ℕ) (b : ℕ → ℂ) (i : ℕ × ℕ) (R : ℝ)
    (hfit : ∀ j ∈ s, |u j| + radius n (width n) i.1 ≤ R) :
    (∫ t in cell n (narrow n) (width n) i,
      ‖residual Y (fun k => b k * mask s c u k) i (t-center i)‖^2) ≤
      (∑ j ∈ s, ‖c j‖)^2 * ∫ x in (-R)..R, ‖residual Y b i x‖^2 := by
  let F := residual Y b i
  have hF : Continuous F := by unfold F residual phase; fun_prop
  let G (x : ℝ) := ‖∑ j ∈ s, c j * F (x+u j)‖^2
  have hG : Continuous G := by unfold G; fun_prop
  simp_rw [residual_modulation]
  exact (GoldbachGRHArcTransport.cell_l2_le n (narrow n) (width n) i G hG (fun _ => sq_nonneg _)).trans
    (interval_window F hF s c u (by unfold radius; positivity) hfit)

theorem eventual_shift_budget :
    ∀ᶠ n : ℕ in atTop,
      (cutoff n:ℝ) * (n:ℝ)^(1/256:ℝ) + 4*(width n:ℝ) ≤ (n:ℝ)^(11/32:ℝ) := by
  have hpow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<5/768)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (2:ℕ), hpow.eventually (eventually_ge_atTop (2:ℝ)),
    GoldbachGRHBudget.eventually_log_pow_le 2 (1/96) (1/32768) (by norm_num) (by norm_num)]
    with n hn h2 hlog
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hc : (cutoff n:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := Nat.floor_le (Real.rpow_nonneg hn0.le _)
  have hraw : (2:ℝ)^(Nat.log 2 (n+2)) ≤ (n:ℝ)^2 := by
    calc
      _ ≤ ((n+2:ℕ):ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n+2 ≠ 0)
      _ ≤ _ := by push_cast; nlinarith [sq_nonneg ((n:ℝ)-2)]
  have ht := Real.log_le_log (by positivity) hraw
  rw [Real.log_pow, Real.log_pow] at ht
  have hlog2 : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogN : (Nat.log 2 (n+2):ℝ) ≤ 4 * Real.log (n:ℝ) := by
    push_cast at ht
    linarith [mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (Nat.log 2 (n+2)) : 0≤(_ : ℝ))]
  have hQ : (narrow n:ℝ) ≤ (n:ℝ)^(1/96:ℝ)/2048 := by
    change (((Nat.log 2 (n+2))^2:ℕ):ℝ) ≤ _
    push_cast
    nlinarith only [hlog, pow_le_pow_left₀ (Nat.cast_nonneg _) hlogN 2]
  have eq₁ : (n:ℝ)^(1/3:ℝ)*(n:ℝ)^(1/256:ℝ)*(n:ℝ)^(5/768:ℝ) = (n:ℝ)^(11/32:ℝ) := by
    rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]; norm_num
  have eq₂ : (n:ℝ)^(1/3:ℝ)*(n:ℝ)^(1/96:ℝ) = (n:ℝ)^(11/32:ℝ) := by
    rw [← Real.rpow_add hn0]; norm_num
  change 2 ≤ (n:ℝ)^(5/768:ℝ) at h2
  have hfirst := mul_le_mul_of_nonneg_left h2
    (by positivity : 0 ≤ (n:ℝ)^(1/3:ℝ)*(n:ℝ)^(1/256:ℝ))
  have hsecond := mul_le_mul hc hQ (Nat.cast_nonneg _) (Real.rpow_nonneg hn0.le _)
  have hfirst' := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (n:ℝ)^(1/256:ℝ))
  unfold width
  push_cast
  linarith only [hfirst, hfirst', hsecond, eq₁, eq₂]

theorem eventual_translation_fits :
    ∀ᶠ n : ℕ in atTop, ∀ (Y : ℝ), (n:ℝ)^(15/16:ℝ) ≤ Y → Y ≤ 4*(n:ℝ) →
      ∀ q : ℕ, 1 ≤ q → q ≤ cutoff n → ∀ m : ℤ, |(m:ℝ)| ≤ (n:ℝ)^(1/256:ℝ) →
        |(m:ℝ)/Y| + radius n (width n) q ≤ Y^(11/30:ℝ)/((q:ℝ)*Y) := by
  filter_upwards [eventual_shift_budget, eventually_ge_atTop (1:ℕ)] with n hb hn
  intro Y hlo hhi q hq hqu m hm
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have hY : 0<Y := (Real.rpow_pos_of_pos hn0 _).trans_le hlo
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hp : (n:ℝ)^(11/32:ℝ) ≤ Y^(11/30:ℝ) := by
    convert Real.rpow_le_rpow (Real.rpow_nonneg hn0.le _) hlo (by norm_num : (0:ℝ) ≤ 11/30) using 1
    rw [← Real.rpow_mul hn0.le]; norm_num
  have hu := mul_le_mul hm (show (q:ℝ) ≤ (cutoff n:ℝ) by exact_mod_cast hqu)
    hq0.le (by positivity)
  have hw : (width n:ℝ) * Y / n ≤ 4*(width n:ℝ) := by
    rw [div_le_iff₀ hn0]
    linarith only [mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg (width n) : 0 ≤ (_:ℝ))]
  rw [abs_div, abs_of_pos hY, le_div_iff₀ (mul_pos hq0 hY)]
  calc
    _ = |(m:ℝ)| * q + (width n:ℝ)*Y/n := by unfold radius; field_simp
    _ ≤ Y^(11/30:ℝ) := by linarith only [hu,hw,hb,hp,mul_comm ((cutoff n):ℝ) ((n:ℝ)^(1/256:ℝ))]

noncomputable def amp (q : ℕ) : ℂ :=
  (ArithmeticFunction.moebius q : ℂ) / (q.totient:ℂ)

theorem amp_sq_sum (U : ℕ) : (∑ i ∈ centers U, ‖amp i.1‖^2)
    ≤ 2*(1+Real.log U)^2 := by
  rw [GoldbachGRHArcs.sum_centers_eq]
  have one_row (q : ℕ) (hq : q ∈ Icc 1 U) :
      (∑ _a ∈ (range (q+1)).filter (fun a => a.Coprime q), ‖amp q‖^2) ≤ 2*(1/(q.totient:ℝ)) := by
    have hp : 0 < q.totient := Nat.totient_pos.mpr (mem_Icc.mp hq).1
    have hpR : 0 < (q.totient:ℝ) := by exact_mod_cast hp
    have hcard : ((range q).filter (fun a => a.Coprime q)).card = q.totient := by
      rw [Nat.totient_eq_card_coprime]
      congr 1
      ext a
      simp only [mem_filter, mem_range]
      exact and_congr_right (fun _ => Nat.coprime_comm)
    have hcard' : ((range (q+1)).filter (fun a => a.Coprime q)).card ≤ 2*q.totient := by
      rw [range_add_one, filter_insert]
      split_ifs
      · have hc := Finset.card_insert_le q ((range q).filter (fun a => a.Coprime q))
        omega
      · omega
    have hμ : ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=q))
    have hA : ‖amp q‖ ≤ 1/(q.totient:ℝ) := by
      simp only [amp, norm_div, Complex.norm_natCast]
      gcongr
    simp only [sum_const, nsmul_eq_mul]
    calc
      _ ≤ (2*(q.totient:ℝ))*(1/(q.totient:ℝ))^2 :=
        mul_le_mul (by exact_mod_cast hcard') (pow_le_pow_left₀ (norm_nonneg _) hA 2)
          (sq_nonneg _) (by positivity)
      _ = _ := by field_simp
  calc
    _ ≤ ∑ q ∈ Icc 1 U, 2*(1/(q.totient:ℝ)) := sum_le_sum one_row
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachEstermann.sum_inv_totient_le U)
      (by norm_num)

private theorem poly_cont (N : ℕ) (b : ℕ → ℂ) : Continuous (poly N b) := by
  unfold poly phase; fun_prop

theorem physical (Y : ℕ) (b : ℕ → ℂ) (i : ℕ × ℕ) (t : ℝ) :
    residual Y b i (t-center i) =
      poly (Y+1) (fun k => b k * (primeWeight k:ℂ)) t -
      amp i.1 * poly (Y+1) (fun k => b k * phase (-((k:ℝ)*center i))) t := by
  simp only [residual, poly, Finset.mul_sum, ← Finset.sum_sub_distrib, add_sub_cancel]
  apply sum_congr rfl
  intro k _
  rw [show (k:ℝ)*(t-center i) = -((k:ℝ)*center i) + (k:ℝ)*t by ring,
    GoldbachFourthMoment.phase_add]
  unfold amp; ring

theorem endpoint_energy (n Y : ℕ) (b : ℕ → ℂ) (hb : 2*width n*cutoff n < n) :
    (∑ i ∈ centers (cutoff n), ∫ t in cell n (narrow n) (width n) i,
      ‖residual Y b i (t-center i)‖^2) ≤
      2*(∑ k ∈ range (Y+1), ‖b k * (primeWeight k:ℂ)‖^2) +
      4*(1+Real.log (cutoff n))^2*(∑ k ∈ range (Y+1), ‖b k‖^2) := by
  let D := cell n (narrow n) (width n)
  let s := centers (cutoff n)
  let P := poly (Y+1) (fun k => b k * (primeWeight k:ℂ))
  let M (i : ℕ × ℕ) := poly (Y+1) (fun k => b k * phase (-((k:ℝ)*center i)))
  let A (t : ℝ) := ‖P t‖^2
  let V (i : ℕ × ℕ) (t : ℝ) := ‖M i t‖^2
  let B := ∑ k ∈ range (Y+1), ‖b k‖^2
  have hA : Continuous A := (poly_cont ..).norm.pow 2
  have hV (i : ℕ × ℕ) : Continuous (V i) := (poly_cont ..).norm.pow 2
  have hI {f : ℝ → ℝ} (hf : Continuous f) (i : ℕ × ℕ) : IntegrableOn f (D i) volume :=
    (hf.intervalIntegrable 0 1).1.mono_set Set.inter_subset_right
  have hInt (i : ℕ × ℕ) : (∫ t in D i, V i t) ≤ B := by
    calc
      _ ≤ ∫ t in Set.Ioc (0:ℝ) 1, V i t := setIntegral_mono_set ((hV i).intervalIntegrable 0 1).1
        (.of_forall (fun t => sq_nonneg _)) Set.inter_subset_right.eventuallySubset
      _ = ∫ t in (0:ℝ)..1, V i t := (intervalIntegral.integral_of_le zero_le_one).symm
      _ = B := by
        dsimp only [V,M,B]
        rw [GoldbachWindow.parseval]
        simp only [norm_mul, show ∀ x, ‖phase x‖ = 1 from fun x => Complex.norm_exp_ofReal_mul_I _, mul_one]
  have hP : (∑ i ∈ s, ∫ t in D i, A t) ≤ ∑ k ∈ range (Y+1), ‖b k * (primeWeight k:ℂ)‖^2 := by
    calc
      _ = ∫ t in ⋃ i ∈ s, D i, A t := (integral_biUnion_finset s
        (fun i _ => GoldbachGRHArcs.measurable_cell _ _ _ i) (GoldbachGRHArcs.cell_disjoint hb)
        (fun i _ => hI hA i)).symm
      _ ≤ ∫ t in Set.Ioc (0:ℝ) 1, A t := by
        apply setIntegral_mono_set (hA.intervalIntegrable 0 1).1 (.of_forall fun t => sq_nonneg _)
        have hUnion : (⋃ i ∈ s, D i) ⊆ Set.Ioc (0:ℝ) 1 :=
          Set.iUnion_subset fun _ => Set.iUnion_subset fun _ => Set.inter_subset_right
        exact hUnion.eventuallySubset
      _ = _ := by rw [← intervalIntegral.integral_of_le zero_le_one]; exact GoldbachWindow.parseval _ _
  have hi (i : ℕ × ℕ) : (∫ t in D i, ‖residual Y b i (t-center i)‖^2) ≤
      2*(∫ t in D i, A t) + (2*‖amp i.1‖^2)*B := by
    simp_rw [physical]
    change (∫ t in D i, ‖P t - amp i.1 * M i t‖^2) ≤ _
    calc
      _ ≤ ∫ t in D i, 2*A t + (2*‖amp i.1‖^2)*V i t := by
        apply setIntegral_mono_on (hI (((poly_cont _ _).sub (continuous_const.mul (poly_cont _ _))).norm.pow 2) i)
          (hI (by fun_prop) i) (GoldbachGRHArcs.measurable_cell _ _ _ i)
        intro t _
        have ht := norm_sub_le (P t) (amp i.1 * M i t)
        rw [norm_mul] at ht
        have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
        change ‖P t - amp i.1 * M i t‖^2 ≤ 2*‖P t‖^2 + (2*‖amp i.1‖^2)*‖M i t‖^2
        nlinarith only [hs, sq_nonneg (‖P t‖ - ‖amp i.1‖ * ‖M i t‖)]
      _ = 2*(∫ t in D i, A t) + (2*‖amp i.1‖^2)*(∫ t in D i, V i t) := by
        rw [integral_add ((hI hA i).const_mul _) ((hI (hV i) i).const_mul _)]
        simp only [integral_const_mul]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (hInt i) (by positivity))
  calc
    _ ≤ ∑ i ∈ s, (2*(∫ t in D i, A t) + (2*‖amp i.1‖^2)*B) := sum_le_sum fun i _ => hi i
    _ = 2*(∑ i ∈ s, ∫ t in D i, A t) + (2*(∑ i ∈ s, ‖amp i.1‖^2))*B := by
      rw [sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ _ := by
      have hs := mul_le_mul_of_nonneg_right (amp_sq_sum (cutoff n)) (show 0 ≤ B by positivity)
      dsimp only [s,B] at *
      linarith only [hP, hs]

section CyclicCutoff

variable {Y : ℕ} [NeZero Y]

noncomputable def block (A B : ℕ) (k : ZMod Y) : ℂ :=
  if A ≤ k.val ∧ k.val < B then 1 else 0

noncomputable def coeff (A B : ℕ) : ZMod Y → ℂ := ZMod.dft.symm (block A B)

theorem coeff_eq (A B : ℕ) (hB : B ≤ Y) (j : ZMod Y) :
    coeff A B j = (Y:ℂ)⁻¹ * ∑ k ∈ Ico A B,
      phase ((k:ℝ) * ((j.val:ℝ)/Y)) := by
  change ZMod.dft.symm (block A B) j = _
  rw [ZMod.invDFT_apply]
  simp only [smul_eq_mul]
  congr 1
  rw [← GoldbachGRHArcs.sum_range_natCast_zmod]
  calc
    _ = ∑ k ∈ range Y, if A ≤ k ∧ k < B then phase ((k:ℝ) * ((j.val:ℝ)/Y)) else 0 := by
      apply sum_congr rfl
      intro k hk
      rw [block, ZMod.val_natCast_of_lt (mem_range.mp hk)]
      split_ifs
      · rw [mul_one]
        simpa only [ZMod.natCast_zmod_val, phase, mul_div_assoc] using
          (GoldbachGRHWindow.stdAddChar_nat_pair (q:=Y) k j.val)
      · simp
    _ = _ := by
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [mem_filter, mem_range, mem_Ico]
      omega

theorem coeff_le_one (A B : ℕ) (hB : B ≤ Y) (j : ZMod Y) : ‖coeff A B j‖ ≤ 1 := by
  rw [coeff_eq A B hB, norm_mul, norm_inv, Complex.norm_natCast]
  have hY : 0 < (Y:ℝ) := by exact_mod_cast NeZero.pos Y
  have hsum := norm_sum_le (Ico A B) (fun k : ℕ => phase ((k:ℝ)*((j.val:ℝ)/Y)))
  simp only [show ∀ x, ‖phase x‖ = 1 from fun x => Complex.norm_exp_ofReal_mul_I _,
    sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at hsum
  rw [inv_mul_le_iff₀ hY, mul_one]
  exact hsum.trans (by exact_mod_cast (Nat.sub_le B A).trans hB)

theorem coeff_decay (A B : ℕ) (hB : B ≤ Y) (j : ZMod Y) (hj : j ≠ 0) :
    ‖coeff A B j‖ ≤ 1/(2*(j.valMinAbs.natAbs:ℝ)) := by
  let θ : ℝ := (j.val:ℝ)/Y
  have hY : 0 < (Y:ℝ) := by exact_mod_cast NeZero.pos Y
  have hd : 0 < j.valMinAbs.natAbs := Int.natAbs_pos.mpr (mt (ZMod.valMinAbs_eq_zero j).mp hj)
  have hdist : |θ - (round θ:ℝ)| = (j.valMinAbs.natAbs:ℝ)/Y := by
    dsimp only [θ]
    rw [ZMod.valMinAbs_natAbs_eq_min, abs_sub_round_div_natCast_eq,
      Nat.mod_eq_of_lt j.val_lt]
  have hpositive : 0 < |θ - (round θ : ℝ)| := by rw [hdist]; exact div_pos (by exact_mod_cast hd) hY
  have hg := goldbach_geometric_sum_le_inv_twice_round_distance θ (B-A) hpositive
  have hg' : ‖∑ t ∈ range (B-A), phase ((t:ℝ)*θ)‖ ≤ 1/(2*|θ - (round θ:ℝ)|) := by
    simpa only [phase, mul_assoc] using hg
  have hs : (∑ k ∈ Ico A B, phase ((k:ℝ)*θ)) =
      phase ((A:ℝ)*θ) * ∑ t ∈ range (B-A), phase ((t:ℝ)*θ) := by
    rw [sum_Ico_eq_sum_range, Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    rw [← GoldbachFourthMoment.phase_add]; congr 1; push_cast; ring
  rw [coeff_eq A B hB, norm_mul, norm_inv, Complex.norm_natCast]
  change (Y:ℝ)⁻¹ * ‖∑ k ∈ Ico A B, phase ((k:ℝ)*θ)‖ ≤ _
  rw [hs, norm_mul, show ‖phase ((A:ℝ)*θ)‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]
  rw [hdist] at hg'
  apply (mul_le_mul_of_nonneg_left hg' (inv_nonneg.mpr hY.le)).trans
  exact le_of_eq (by field_simp)

noncomputable def lowSet (T : ℕ) : Finset (ZMod Y) :=
  univ.filter (fun j => j.valMinAbs.natAbs ≤ T)

theorem synthesis (A B : ℕ) (k : ZMod Y) :
    (∑ j : ZMod Y, coeff A B j * ZMod.stdAddChar (-(j*k))) = block A B k := by
  have h := congrFun (ZMod.dft.apply_symm_apply (block (Y:=Y) A B)) k
  simpa only [ZMod.dft_apply, smul_eq_mul, coeff, mul_comm] using h

theorem cutoff_parseval (A B T : ℕ) :
    (∑ k : ZMod Y, ‖block A B k -
      ∑ j ∈ lowSet (Y:=Y) T, coeff A B j * ZMod.stdAddChar (-(j*k))‖^2) =
    (Y:ℝ) * ∑ j : ZMod Y, ‖if T < j.valMinAbs.natAbs then coeff A B j else 0‖^2 := by
  let v (j : ZMod Y) := if T < j.valMinAbs.natAbs then coeff A B j else 0
  have hid (k : ZMod Y) :
      block A B k - ∑ j ∈ lowSet (Y:=Y) T, coeff A B j * ZMod.stdAddChar (-(j*k)) =
      ∑ j : ZMod Y, v j * ZMod.stdAddChar ((-k)*j) := by
    rw [← synthesis A B k, lowSet, Finset.sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    dsimp [v]
    by_cases h : j.valMinAbs.natAbs ≤ T <;> simp [h,not_lt.mpr,not_le.mp,mul_comm]
  simp_rw [hid]
  calc
    _ = ∑ a : ZMod Y, ‖∑ j : ZMod Y, v j * ZMod.stdAddChar (a*j)‖^2 := by
      exact Fintype.sum_equiv (Equiv.neg (ZMod Y)) _ _ (fun a => rfl)
    _ = _ := GoldbachGRHWindow.additive_energy v

noncomputable def recipTail (T k : ℕ) : ℝ := if T < k then 1/(k:ℝ)^2 else 0

theorem recipTail_nonneg (T k : ℕ) : 0 ≤ recipTail T k := by unfold recipTail; split <;> positivity

theorem recipTail_sum (T : ℕ) (hT : 0 < T) (N : ℕ) :
    (∑ k ∈ range N, recipTail T k) ≤ 1/(T:ℝ) := by
  have telesc (M : ℕ) : (∑ k ∈ range M, recipTail T (k+1)) ≤
      1/(T:ℝ) - 1/((max T M:ℕ):ℝ) := by
    induction M with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      by_cases h : T ≤ m
      · rw [max_eq_right (h.trans (Nat.le_succ _))]
        rw [max_eq_right h] at ih
        have hm : (0:ℝ) < m := by exact_mod_cast hT.trans_le h
        have hp : (0:ℝ) < (m:ℝ)+1 := by positivity
        have hstep : 1/((m:ℝ)+1)^2 ≤ 1/(m:ℝ) - 1/((m:ℝ)+1) := by
          field_simp
          nlinarith
        have ht : recipTail T (m+1) = 1/((m:ℝ)+1)^2 := by
          simp only [recipTail, ite_eq_left (Nat.lt_succ_of_le h), Nat.cast_add, Nat.cast_one]
        rw [ht, Nat.cast_succ]
        linarith only [ih,hstep]
      · have he : m+1 ≤ T := by omega
        rw [max_eq_left he, recipTail, ite_eq_right (not_lt.mpr he), add_zero]
        simpa only [max_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge h))] using ih
  have hz : recipTail T 0 = 0 := by simp [recipTail]
  have hmore : (∑ k ∈ range N, recipTail T k) ≤ ∑ k ∈ range (N+1), recipTail T k :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ _)) (fun k _ _ => recipTail_nonneg T k)
  rw [sum_range_succ',hz,add_zero] at hmore
  exact hmore.trans ((telesc N).trans (sub_le_self _ (by positivity)))

theorem cutoff_error (A B T : ℕ) (hB : B ≤ Y) (hT : 0 < T) :
    (∑ k : ZMod Y, ‖block A B k -
      ∑ j ∈ lowSet (Y:=Y) T, coeff A B j * ZMod.stdAddChar (-(j*k))‖^2) ≤
        (Y:ℝ) / (2*T) := by
  rw [cutoff_parseval]
  have hcoef (j : ZMod Y) :
      ‖if T < j.valMinAbs.natAbs then coeff A B j else 0‖^2 ≤
        1/4 * (recipTail T j.val + recipTail T (-j).val) := by
    by_cases h : T < j.valMinAbs.natAbs
    · have hj : j ≠ 0 := by rintro rfl; simp at h
      let : NeZero j := ⟨hj⟩
      rw [ite_eq_left h]
      have hd := pow_le_pow_left₀ (norm_nonneg _) (coeff_decay A B hB j hj) 2
      have hsub : recipTail T j.valMinAbs.natAbs ≤ recipTail T j.val + recipTail T (-j).val := by
        rw [ZMod.valMinAbs_natAbs_eq_min, ← ZMod.val_neg_of_ne_zero j]
        rcases le_total j.val (-j).val with hle|hle
        · rw [min_eq_left hle]; linarith [recipTail_nonneg T (-j).val]
        · rw [min_eq_right hle]; linarith [recipTail_nonneg T j.val]
      have heq : (1/(2*(j.valMinAbs.natAbs:ℝ)))^2 = 1/4 * recipTail T j.valMinAbs.natAbs := by
        rw [recipTail, ite_eq_left h]; ring
      rw [heq] at hd
      linarith
    · simp only [ite_eq_right h, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg (by norm_num) (add_nonneg (recipTail_nonneg T j.val) (recipTail_nonneg T (-j).val))
  have hs : (∑ j : ZMod Y, recipTail T j.val) ≤ 1/(T:ℝ) := by
    rw [← GoldbachGRHArcs.sum_range_natCast_zmod Y (fun j => recipTail T j.val)]
    refine le_trans (le_of_eq (sum_congr rfl (fun k hk => ?_))) (recipTail_sum T hT Y)
    rw [ZMod.val_natCast_of_lt (mem_range.mp hk)]
  have hsneg : (∑ j : ZMod Y, recipTail T (-j).val) = ∑ k : ZMod Y, recipTail T k.val :=
    Fintype.sum_equiv (Equiv.neg (ZMod Y)) _ _ (fun k => rfl)
  have hsum := sum_le_sum (s:=univ) (fun j _ => hcoef j)
  rw [← Finset.mul_sum, sum_add_distrib, hsneg] at hsum
  have ha : (∑ j : ZMod Y, ‖if T < j.valMinAbs.natAbs then coeff A B j else 0‖^2) ≤
      1/(2*(T:ℝ)) := by
    rw [div_mul_eq_div_div]
    linarith only [hsum, hs, (show 1 / 2 / (T:ℝ) = 1 / (T:ℝ) / 2 by ring)]
  simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg Y : 0 ≤ (_:ℝ))

noncomputable def freq (j : ZMod Y) : ℝ := -(j.valMinAbs:ℝ)/Y

theorem mask_value (A B T k : ℕ) :
    mask (lowSet (Y:=Y) T) (coeff A B) freq k =
      ∑ j ∈ lowSet (Y:=Y) T, coeff A B j * ZMod.stdAddChar (-(j*(k:ZMod Y))) := by
  apply sum_congr rfl
  intro j _
  congr 1
  have h := ZMod.stdAddChar_coe (N:=Y) (-(j.valMinAbs*(k:ℤ)))
  push_cast at h
  rw [h]
  unfold phase freq
  congr 1
  push_cast
  ring

theorem physical_cutoff_error (A B T : ℕ) (hB : B ≤ Y) (hT : 0<T) :
    (∑ k ∈ range Y, ‖(if A ≤ k ∧ k < B then (1:ℂ) else 0) -
      mask (lowSet (Y:=Y) T) (coeff A B) freq k‖^2) ≤ (Y:ℝ)/(2*T) := by
  have he := cutoff_error (Y:=Y) A B T hB hT
  rw [← GoldbachGRHArcs.sum_range_natCast_zmod] at he
  refine le_trans (le_of_eq (sum_congr rfl (fun k hk => ?_))) he
  rw [mask_value, block, ZMod.val_natCast_of_lt (mem_range.mp hk)]

theorem low_coeff_norm (A B T : ℕ) (hB : B ≤ Y) :
    (∑ j ∈ lowSet (Y:=Y) T, ‖coeff A B j‖) ≤ 2*(T:ℝ)+1 := by
  have hc : (lowSet (Y:=Y) T).card ≤ (Icc (-(T:ℤ)) T).card := by
    apply card_le_card_of_injOn ZMod.valMinAbs _ ZMod.injective_valMinAbs.injOn
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    have h' : |j.valMinAbs| ≤ (T:ℤ) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast h
    exact mem_Icc.mpr (abs_le.mp h')
  rw [Int.card_Icc] at hc
  have hc' : (lowSet (Y:=Y) T).card ≤ 2*T+1 := by omega
  calc
    _ ≤ ∑ _j ∈ lowSet (Y:=Y) T, (1:ℝ) := sum_le_sum fun j _ => coeff_le_one A B hB j
    _ ≤ _ := by simpa using (show (((lowSet (Y:=Y) T).card):ℝ) ≤ 2*(T:ℝ)+1 by exact_mod_cast hc')

end CyclicCutoff

noncomputable def cellEnergy (n Y : ℕ) (b : ℕ → ℂ) : ℝ :=
  ∑ i ∈ centers (cutoff n), ∫ t in cell n (narrow n) (width n) i,
    ‖residual Y b i (t-center i)‖^2

noncomputable def wholeArcEnergy (n Y : ℕ) (b : ℕ → ℂ) (R : ℕ → ℝ) : ℝ :=
  ∑ i ∈ centers (cutoff n), ∫ v in (-(R i.1))..(R i.1), ‖residual Y b i v‖^2

theorem cellEnergy_add (n Y : ℕ) (b d : ℕ → ℂ) :
    cellEnergy n Y (fun k => b k + d k) ≤ 2*(cellEnergy n Y b + cellEnergy n Y d) := by
  let D := cell n (narrow n) (width n)
  have hi (b : ℕ → ℂ) (i : ℕ × ℕ) :
      IntegrableOn (fun t => ‖residual Y b i (t-center i)‖^2) (D i) volume := by
    apply IntegrableOn.mono_set _ Set.inter_subset_right
    exact (Continuous.intervalIntegrable (by unfold residual phase; fun_prop) 0 1).1
  have hr (i : ℕ × ℕ) (v : ℝ) : residual Y (fun k => b k+d k) i v = residual Y b i v + residual Y d i v := by
    simp only [residual, add_mul, sum_add_distrib]
  unfold cellEnergy
  rw [← sum_add_distrib, Finset.mul_sum]
  apply sum_le_sum
  intro i _
  calc
    _ ≤ ∫ t in D i, 2*(‖residual Y b i (t-center i)‖^2 + ‖residual Y d i (t-center i)‖^2) := by
      apply setIntegral_mono_on (hi _ i) (((hi b i).add (hi d i)).const_mul 2)
        (GoldbachGRHArcs.measurable_cell _ _ _ _)
      intro t _
      rw [hr]
      have h := pow_le_pow_left₀ (norm_nonneg _)
        (norm_add_le (residual Y b i (t-center i)) (residual Y d i (t-center i))) 2
      simp only [Pi.add_apply]
      nlinarith only [h, sq_nonneg (‖residual Y b i (t-center i)‖ - ‖residual Y d i (t-center i)‖)]
    _ = _ := by rw [integral_const_mul, integral_add (hi b i) (hi d i)]

theorem block_transfer (n Y A B T : ℕ) [NeZero Y] (w : ℕ → ℂ) (R : ℕ → ℝ)
    (hB : B ≤ Y) (hT : 0 < T) (hw : ∀ k, ‖w k‖ ≤ 1)
    (hflat : ∀ k ∈ Ico A B, w k = 1) (hend : w Y = 0)
    (hb : 2*width n*cutoff n < n) (hR : ∀ q, 0 ≤ R q)
    (hfit : ∀ i ∈ centers (cutoff n), ∀ j ∈ lowSet (Y:=Y) T,
      |freq j| + radius n (width n) i.1 ≤ R i.1) :
    cellEnergy n Y (fun k => if A ≤ k ∧ k < B then 1 else 0) ≤
      2*((2*(T:ℝ)+1)^2 * wholeArcEnergy n Y w R +
        (2*(Real.log Y)^2 + 4*(1+Real.log (cutoff n))^2) * ((Y:ℝ)/(2*T))) := by
  let χ (k : ℕ) : ℂ := if A ≤ k ∧ k < B then 1 else 0
  let m := mask (lowSet (Y:=Y) T) (coeff A B) freq
  let lo (k : ℕ) := w k * m k
  let remn (k : ℕ) := w k * (χ k-m k)
  have hid : χ = fun k => lo k + remn k := by
    funext k
    by_cases h : A ≤ k ∧ k < B
    · simp [χ,lo,remn,h,hflat k (mem_Ico.mpr h)]
    · simp [χ,lo,remn,h]
  have he0 : remn Y = 0 := by simp [remn,hend]
  have htail : (∑ k ∈ range (Y+1), ‖remn k‖^2) ≤ (Y:ℝ)/(2*T) := by
    rw [sum_range_succ, he0]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    refine le_trans (sum_le_sum (fun k _ => ?_)) (physical_cutoff_error (Y:=Y) A B T hB hT)
    dsimp only [remn]; rw [norm_mul]
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_of_le_one_left (norm_nonneg _) (hw k)
  have hlog : 0 ≤ Real.log (Y:ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.pos Y)
  have hpr (k : ℕ) (hk : k ∈ range (Y+1)) : ‖(primeWeight k : ℂ)‖ ≤ Real.log Y := by
    by_cases hp : k.Prime
    · have hk0 : 0 ≤ Real.log (k:ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
      simpa only [primeWeight, ite_eq_left hp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk0] using
        Real.log_le_log (by exact_mod_cast hp.pos : (0:ℝ)<k)
          (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk) : (k:ℝ)≤Y)
    · simpa [primeWeight, hp] using hlog
  have htw : (∑ k ∈ range (Y+1), ‖remn k * (primeWeight k:ℂ)‖^2) ≤
      (Y:ℝ)/(2*T) * (Real.log Y)^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right htail (sq_nonneg _))
    rw [Finset.sum_mul]
    apply sum_le_sum
    intro k hk
    rw [norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hpr k hk) 2) (sq_nonneg _)
  have hrem : cellEnergy n Y remn ≤
      (2*(Real.log Y)^2+4*(1+Real.log (cutoff n))^2)*((Y:ℝ)/(2*T)) := by
    have ht := endpoint_energy n Y remn hb
    have hx := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 4*(1+Real.log (cutoff n))^2)
    unfold cellEnergy
    linarith only [ht,htw,hx]
  have hlo : cellEnergy n Y lo ≤ (2*(T:ℝ)+1)^2 * wholeArcEnergy n Y w R := by
    unfold cellEnergy wholeArcEnergy
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    have hc := cell_window (lowSet (Y:=Y) T) (coeff A B) freq n Y w i (R i.1) (hfit i hi)
    apply hc.trans
    apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun j _ => norm_nonneg _)
      (low_coeff_norm A B T hB) 2)
    exact intervalIntegral.integral_nonneg (by linarith [hR i.1]) (fun t _ => sq_nonneg _)
  change cellEnergy n Y χ ≤ _
  rw [hid]
  exact (cellEnergy_add n Y lo remn).trans (mul_le_mul_of_nonneg_left (add_le_add hlo hrem) (by norm_num))

/- A truncated final block is included by capping every breakpoint at n+1.
The first block also contains zero, which is needed for the principal model. -/
def edge (n j : ℕ) : ℕ := if j = 0 then 0 else min (2^j) (n+1)
def scale (j : ℕ) : ℕ := 4 * 2^j
def count (n : ℕ) : ℕ := Nat.log 2 n + 1

noncomputable def sharp (n j k : ℕ) : ℂ :=
  if edge n j ≤ k ∧ k < edge n (j+1) then 1 else 0

theorem edge_le_next (n j : ℕ) : edge n j ≤ edge n (j+1) := by
  by_cases hj : j = 0
  · simp [edge,hj]
  · simp only [edge, ite_eq_right hj, Nat.succ_ne_zero, ite_false, pow_succ]
    omega

theorem edge_final (n : ℕ) : edge n (count n) = n+1 := by
  simp only [edge,count,Nat.succ_ne_zero,ite_false]
  exact min_eq_right (Nat.lt_pow_succ_log_self (by norm_num : 1<2) n)

theorem scale_pos (j : ℕ) : 0 < scale j := by unfold scale; positivity

theorem scale_le (n j : ℕ) (hn : 1 ≤ n) (hj : j ∈ range (count n)) : scale j ≤ 4*n := by
  have hlog : j ≤ Nat.log 2 n := Nat.le_of_lt_succ (mem_range.mp hj)
  exact Nat.mul_le_mul_left 4 ((Nat.pow_le_pow_right (by omega : 0<2) hlog).trans
    (Nat.pow_log_le_self 2 (by omega)))

theorem edge_le_scale (n j : ℕ) : edge n (j+1) ≤ scale j := by
  simp only [edge, Nat.succ_ne_zero, ite_false, scale, pow_succ]
  omega

theorem blocks_sum {M : Type*} [AddCommMonoid M] (n a : ℕ) (g : ℕ → M) :
    (∑ j ∈ range a, ∑ k ∈ Ico (edge n j) (edge n (j+1)), g k) =
      ∑ k ∈ range (edge n a), g k := by
  induction a with
  | zero => simp [edge]
  | succ a ih =>
    rw [sum_range_succ, ih]
    exact Finset.sum_range_add_sum_Ico g (edge_le_next n a)

theorem residual_decompose (n : ℕ) (i : ℕ × ℕ) (v : ℝ) :
    residual n (fun _ => 1) i v =
      ∑ j ∈ range (count n), residual (scale j) (sharp n j) i v := by
  let term (k : ℕ) := (primeWeight k:ℂ) * phase ((k:ℝ)*(center i+v)) -
    amp i.1 * phase ((k:ℝ)*v)
  have hr (j : ℕ) : residual (scale j) (sharp n j) i v =
      ∑ k ∈ Ico (edge n j) (edge n (j+1)), term k := by
    unfold residual
    change (∑ k ∈ range (scale j + 1), sharp n j k * term k) = _
    simp only [sharp, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    congr 1
    ext k
    simp only [mem_filter,mem_range,mem_Ico]
    have h := edge_le_scale n j
    omega
  simp_rw [hr]
  rw [blocks_sum,edge_final]
  simp [residual,term,amp]

theorem mass_le_blocks (n : ℕ) :
    mass n ≤ (count n:ℝ) * ∑ j ∈ range (count n), cellEnergy n (scale j) (sharp n j) := by
  let s := centers (cutoff n)
  let D := cell n (narrow n) (width n)
  let f (i : ℕ × ℕ) (j : ℕ) (t : ℝ) := residual (scale j) (sharp n j) i (t-center i)
  have hf (i : ℕ × ℕ) (j : ℕ) : Continuous (f i j) := by unfold f residual phase; fun_prop
  have hi (i : ℕ × ℕ) (j : ℕ) : IntegrableOn (fun t => ‖f i j t‖^2) (D i) volume :=
    (((hf i j).norm.pow 2).intervalIntegrable 0 1).1.mono_set Set.inter_subset_right
  have hLoc (i : ℕ × ℕ) :
      (∫ t in D i, ‖primeSum n t - model n i t‖^2) ≤
        (count n:ℝ) * ∑ j ∈ range (count n), ∫ t in D i, ‖f i j t‖^2 := by
    have hrep (t : ℝ) : primeSum n t - model n i t = ∑ j ∈ range (count n), f i j t :=
      (residual_one n i t).symm.trans (residual_decompose n i (t-center i))
    have hc : Continuous (fun t => ∑ j ∈ range (count n), f i j t) :=
      continuous_finsetSum _ (fun j _ => hf i j)
    simp_rw [hrep]
    calc
      _ ≤ ∫ t in D i, (count n:ℝ) * ∑ j ∈ range (count n), ‖f i j t‖^2 := by
        have hleft : IntegrableOn (fun t => ‖∑ j ∈ range (count n), f i j t‖^2) (D i) volume :=
          ((hc.norm.pow 2).intervalIntegrable 0 1).1.mono_set Set.inter_subset_right
        have hright : IntegrableOn (fun t => (count n:ℝ) * ∑ j ∈ range (count n), ‖f i j t‖^2) (D i) volume :=
          (integrable_finsetSum _ (fun j _ => hi i j)).const_mul _
        apply setIntegral_mono_on hleft hright (GoldbachGRHArcs.measurable_cell _ _ _ _)
        intro t _
        have h := weighted_sq (range (count n)) (fun _ => (1:ℂ)) (fun j => f i j t)
        simpa using h
      _ = _ := by rw [integral_const_mul, integral_finsetSum (range (count n)) (fun j _ => hi i j)]
  unfold mass cellEnergy
  calc
    _ ≤ ∑ i ∈ s, (count n:ℝ) * ∑ j ∈ range (count n), ∫ t in D i, ‖f i j t‖^2 :=
      sum_le_sum (fun i _ => hLoc i)
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]

noncomputable def wideRadius (Y q : ℕ) : ℝ := (Y:ℝ)^(11/30:ℝ) / ((q:ℝ)*Y)

noncomputable def smoothMass (Y : ℕ) (w : ℝ → ℂ) : ℝ :=
  ∑ i ∈ centers ⌊(Y:ℝ)^(11/30:ℝ)⌋₊, ∫ v in (-(wideRadius Y i.1))..(wideRadius Y i.1),
    ‖residual Y (fun k => w ((k:ℝ)/Y)) i v‖^2

def SmoothEstimate : Prop :=
  ∃ (w : ℝ → ℂ) (C c : ℝ), 0 < C ∧ 0 < c ∧ c ≤ 1 ∧
    (∀ t, ‖w t‖ ≤ 1) ∧ (∀ t ∈ Set.Icc (1/4:ℝ) (1/2), w t = 1) ∧ w 1 = 0 ∧
    ∀ᶠ Y : ℕ in atTop, smoothMass Y w ≤ C*(Y:ℝ)^(1-c)

theorem whole_le_smoothMass (n Y : ℕ) (w : ℝ → ℂ) (hn : 1 ≤ n)
    (hY : (n:ℝ)^(15/16:ℝ) ≤ (Y:ℝ)) :
    wholeArcEnergy n Y (fun k => w ((k:ℝ)/Y)) (wideRadius Y) ≤ smoothMass Y w := by
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hu : cutoff n ≤ ⌊(Y:ℝ)^(11/30:ℝ)⌋₊ := by
    apply Nat.le_floor
    calc
      (cutoff n:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := Nat.floor_le (Real.rpow_nonneg hn0 _)
      _ ≤ (n:ℝ)^(11/32:ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = ((n:ℝ)^(15/16:ℝ))^(11/30:ℝ) := by rw [← Real.rpow_mul hn0]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hn0 _) hY (by norm_num)
  apply sum_le_sum_of_subset_of_nonneg (GoldbachGRHArcs.centers_mono hu)
  intro i _ _
  have hR : 0 ≤ wideRadius Y i.1 := by unfold wideRadius; positivity
  exact intervalIntegral.integral_nonneg (by linarith) (fun t _ => sq_nonneg _)

theorem crude_energy (n Y : ℕ) (b : ℕ → ℂ) (hY : 1 ≤ Y) (hw : ∀ k, ‖b k‖ ≤ 1)
    (hb : 2*width n*cutoff n < n) :
    cellEnergy n Y b ≤ (2*(Real.log Y)^2 + 4*(1+Real.log (cutoff n))^2)*((Y:ℝ)+1) := by
  have hlog : 0 ≤ Real.log (Y:ℝ) := Real.log_nonneg (by exact_mod_cast hY)
  have he : (∑ k ∈ range (Y+1), ‖b k‖^2) ≤ (Y:ℝ)+1 := by
    calc
      _ ≤ ∑ _ ∈ range (Y+1), (1:ℝ)^2 :=
        sum_le_sum (fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hw k) 2)
      _ = _ := by simp
  have hp : (∑ k ∈ range (Y+1), ‖b k*(primeWeight k:ℂ)‖^2) ≤ ((Y:ℝ)+1)*(Real.log Y)^2 := by
    calc
      _ ≤ ∑ _ ∈ range (Y+1), (Real.log Y)^2 := by
        apply sum_le_sum
        intro k hk
        apply pow_le_pow_left₀ (norm_nonneg _)
        rw [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) (hw k)).trans ?_
        by_cases h : k.Prime
        · have hpos : 0 ≤ Real.log (k:ℝ) := Real.log_nonneg (by exact_mod_cast h.one_lt.le)
          simp only [primeWeight,ite_eq_left h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hpos]
          exact Real.log_le_log (by exact_mod_cast h.pos) (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk))
        · simpa [primeWeight,h] using hlog
      _ = _ := by simp [sum_const, nsmul_eq_mul]
  have h := endpoint_energy n Y b hb
  have h' := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*(1+Real.log (cutoff n))^2)
  unfold cellEnergy
  linarith only [hp,h,h']

theorem log_cost (n Y : ℕ) (hn : 1≤n) (hY : 1≤Y) (hc : 1≤cutoff n) (hcn : cutoff n ≤ n)
    (hYn : Y ≤ 4*n) :
    2*(Real.log Y)^2 + 4*(1+Real.log (cutoff n))^2 ≤ 36*(1+Real.log n)^2 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hln : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg hn1
  have hly : 0 ≤ Real.log (Y:ℝ) := Real.log_nonneg (by exact_mod_cast hY)
  have hlc : 0 ≤ Real.log (cutoff n:ℝ) := Real.log_nonneg (by exact_mod_cast hc)
  have h1 := Real.log_le_log (by exact_mod_cast hY : (0:ℝ)<Y)
    (by exact_mod_cast hYn : (Y:ℝ) ≤ 4*n)
  rw [Real.log_mul (by norm_num) hn0.ne'] at h1
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  have hy' : Real.log (Y:ℝ) ≤ 4*(1+Real.log (n:ℝ)) := by linarith
  have hc' : 1+Real.log (cutoff n:ℝ) ≤ 1+Real.log (n:ℝ) :=
    add_le_add_right (Real.log_le_log (by exact_mod_cast hc) (by exact_mod_cast hcn)) 1
  nlinarith only [pow_le_pow_left₀ hly hy' 2, pow_le_pow_left₀ (by linarith : 0 ≤ 1+Real.log (cutoff n:ℝ)) hc' 2]

theorem count_cost (n : ℕ) (hn : 1≤n) : (count n:ℝ) ≤ 5*(1+Real.log n) := by
  have hpow : (2:ℝ)^(Nat.log 2 n) ≤ (n:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have h2 : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (Nat.log 2 n) : 0 ≤ (_:ℝ))
  have hnlog := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ)≤n)
  unfold count; push_cast; linarith

private theorem block_budget {X Y L T C c τ : ℝ} (hX : 1≤X) (hY : 0≤Y) (hY4 : Y≤4*X)
    (hL : 1≤L) (hC : 0<C) (hc : 0≤c) (hc1 : c≤1) (hτ : 0≤τ) (hτc : 3*τ≤c)
    (hT1 : 1≤T) (hTl : X^τ≤2*T) (hTu : T≤X^τ) :
    2*((2*T+1)^2*(C*Y^(1-c)) + 36*L^2*(Y/(2*T))) ≤ (72*C+288)*L^2*X^(1-τ) := by
  have hX0 : 0<X := by linarith
  have h1c : 0≤1-c := by linarith
  have hp : 1≤X^τ := Real.one_le_rpow hX hτ
  have hYpow : Y^(1-c) ≤ 4*X^(1-c) := calc
    _ ≤ (4*X)^(1-c) := Real.rpow_le_rpow hY hY4 h1c
    _ = (4:ℝ)^(1-c)*X^(1-c) := Real.mul_rpow (by norm_num) hX0.le
    _ ≤ 4*X^(1-c) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hX0.le _)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1:ℝ)≤4) (by linarith : 1-c ≤ 1)
  have hco : (2*T+1)^2 ≤ (3*X^τ)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h1 : (2*T+1)^2*(C*Y^(1-c)) ≤ 36*C*X^(1-τ) := calc
    _ ≤ (3*X^τ)^2*(C*(4*X^(1-c))) := by gcongr
    _ = 36*C*X^(τ+τ+(1-c)) := by rw [Real.rpow_add hX0, Real.rpow_add hX0]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) (by positivity)
  have h2 : Y/(2*T) ≤ 4*X^(1-τ) := calc
    _ ≤ 4*X/X^τ := div_le_div₀ (by positivity) hY4 (by positivity) hTl
    _ = _ := by rw [Real.rpow_sub hX0, Real.rpow_one]; ring
  have hL2 : 1≤L^2 := one_le_pow₀ hL
  have hm := mul_le_mul_of_nonneg_left hL2 (by positivity : 0≤36*C*X^(1-τ))
  have ht := mul_le_mul_of_nonneg_left h2 (by positivity : 0≤36*L^2)
  linarith only [h1,hm,ht]

private theorem bound_each (n j T : ℕ) (w : ℝ → ℂ) (C c τ : ℝ)
    (hn : 1≤n) (hj : j ∈ range (count n)) (hC : 0<C) (hc : 0<c) (hc1 : c≤1)
    (hτ : 0≤τ) (hτsmall : τ ≤ 1/512) (hτc : 3*τ≤c)
    (hm : 1≤T) (hTl : (n:ℝ)^τ ≤ 2*(T:ℝ)) (hTu : (T:ℝ)≤(n:ℝ)^τ)
    (h4 : 4 < (n:ℝ)^(15/16:ℝ)) (hcut : 1≤cutoff n) (hcn : cutoff n≤n)
    (hb : 2*width n*cutoff n<n)
    (hw : ∀ t, ‖w t‖ ≤ 1) (hflat : ∀ t ∈ Set.Icc (1/4:ℝ) (1/2), w t=1) (hend : w 1=0)
    (hfit : ∀ Y : ℝ, (n:ℝ)^(15/16:ℝ) ≤ Y → Y ≤ 4*(n:ℝ) →
      ∀ q : ℕ, 1 ≤ q → q ≤ cutoff n → ∀ m : ℤ, |(m:ℝ)| ≤ (n:ℝ)^(1/256:ℝ) →
        |(m:ℝ)/Y| + radius n (width n) q ≤ Y^(11/30:ℝ)/((q:ℝ)*Y))
    (hsm : ∀ Y : ℕ, (n:ℝ)^(15/16:ℝ) ≤ (Y:ℝ) → smoothMass Y w ≤ C*(Y:ℝ)^(1-c)) :
    cellEnergy n (scale j) (sharp n j) ≤
      (72*C+288)*(1+Real.log n)^2*(n:ℝ)^(1-τ) := by
  let Y := scale j
  have hY0 : 0 < Y := scale_pos j
  let : NeZero Y := ⟨hY0.ne'⟩
  have hYr : 0 < (Y:ℝ) := by exact_mod_cast hY0
  have hY4 := scale_le n j hn hj
  have hY4r : (Y:ℝ) ≤ 4*(n:ℝ) := by exact_mod_cast hY4
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hL : 1≤1+Real.log (n:ℝ) := by linarith [Real.log_nonneg hn1]
  have hK := log_cost n Y hn hY0 hcut hcn hY4
  by_cases large : (n:ℝ)^(15/16:ℝ) ≤ (Y:ℝ)
  · have hj0 : j ≠ 0 := by
      intro h
      have hy : Y = 4 := by simp [Y,scale,h]
      rw [hy] at large
      norm_num at large
      linarith
    have hpos : 2^j≤n := by
      have hs := scale_le n j hn hj
      unfold scale at hs; omega
    have hwI (k : ℕ) (hk : k ∈ Ico (edge n j) (edge n (j+1))) : w ((k:ℝ)/Y) = 1 := by
      apply hflat
      obtain ⟨hlo,hhi⟩ := mem_Ico.mp hk
      simp only [edge, ite_eq_right hj0, min_eq_left (by omega : 2^j≤n+1)] at hlo
      simp only [edge, Nat.succ_ne_zero, ite_false, lt_min_iff, pow_succ] at hhi
      have hyl : Y ≤ 4*k := by dsimp [Y,scale]; omega
      have hyu : 2*k ≤ Y := by dsimp [Y,scale]; omega
      refine ⟨(le_div_iff₀ hYr).2 ?_,(div_le_iff₀ hYr).2 ?_⟩
      · linarith only [show (Y:ℝ) ≤ 4*k by exact_mod_cast hyl]
      · linarith only [show (2:ℝ)*k ≤ Y by exact_mod_cast hyu]
    have hfit' (i : ℕ × ℕ) (hi : i ∈ centers (cutoff n)) (l : ZMod Y)
        (hl : l ∈ lowSet (Y:=Y) T) :
        |freq l| + radius n (width n) i.1 ≤ wideRadius Y i.1 := by
      have hmag : |(l.valMinAbs:ℝ)| ≤ T := by
        have hz : |l.valMinAbs| ≤ (T:ℤ) := by
          rw [← Int.natCast_natAbs]; exact_mod_cast (mem_filter.mp hl).2
        exact_mod_cast hz
      have hτ' : τ ≤ (1/256:ℝ) := by linarith
      obtain ⟨hq,hqu,_,_⟩ := GoldbachGRHArcs.mem_centers.mp hi
      have hx := hfit Y large hY4r i.1 hq hqu (-l.valMinAbs)
        (by simpa only [Int.cast_neg,abs_neg] using hmag.trans (hTu.trans
          (Real.rpow_le_rpow_of_exponent_le hn1 hτ')))
      simpa only [freq,wideRadius,Int.cast_neg] using hx
    have hWhole := (whole_le_smoothMass n Y w hn large).trans (hsm Y large)
    have ht := block_transfer n Y (edge n j) (edge n (j+1)) T (fun k => w ((k:ℝ)/Y))
      (wideRadius Y) (edge_le_scale n j) hm (fun k => hw _) hwI
      (by simpa only [div_self hYr.ne'] using hend) hb (fun q => by unfold wideRadius; positivity) hfit'
    have hbudget := block_budget hn1 hYr.le hY4r hL hC hc.le hc1 hτ hτc
      (show (1:ℝ)≤T by exact_mod_cast hm) hTl hTu
    apply ht.trans
    apply le_trans _ hbudget
    gcongr
  · have hsharp (k : ℕ) : ‖sharp n j k‖ ≤ 1 := by unfold sharp; split <;> simp
    have he := crude_energy n Y (sharp n j) hY0 hsharp hb
    have hy : (Y:ℝ)+1 ≤ 2*(n:ℝ)^(1-τ) := by
      have h₁ := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : (15/16:ℝ)≤1-τ)
      have h₂ := Real.one_le_rpow hn1 (by linarith : 0≤1-τ)
      linarith only [lt_of_not_ge large,h₁,h₂]
    have ha := mul_le_mul hK hy (by positivity : 0 ≤ (Y:ℝ)+1)
      (by positivity : 0 ≤ 36*(1+Real.log (n:ℝ))^2)
    have hpos : 0 ≤ C*(1+Real.log (n:ℝ))^2*(n:ℝ)^(1-τ) := by positivity
    have hpos' : 0 ≤ (1+Real.log (n:ℝ))^2*(n:ℝ)^(1-τ) := by positivity
    linarith only [he,ha,hpos,hpos']

/-- Transfer a uniform smooth arc estimate for a fixed weight to the unsmoothed,
asymmetric cutoffs of the assigned statement. -/
theorem of_smooth (h : SmoothEstimate) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n ≥ N, Even n → -(e*(n:ℝ)) ≤ (band n).re := by
  apply of_energy
  obtain ⟨w,C,c,hC,hc,hc1,hw,hflat,hend,hsmooth⟩ := h
  let τ : ℝ := min (c/4) (1/512)
  have hτ : 0 < τ := by unfold τ; positivity
  have hτcap : τ ≤ 1/512 := min_le_right _ _
  have hτc : 3*τ ≤ c := by have hh : τ≤c/4 := min_le_left _ _; linarith
  let K := 72*C+288
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp hsmooth
  have hgrowth := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<15/16)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hloggrowth := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  intro d hd
  have hlogs := GoldbachGRHBudget.eventually_log_pow_le 5 τ (d/(800*K)) hτ (by positivity)
  filter_upwards [GoldbachGRHBudget.eventual_geometry,eventual_translation_fits,
    hgrowth.eventually (eventually_ge_atTop (max 5 (Y₀:ℝ))),
    hloggrowth.eventually (eventually_ge_atTop (1:ℝ)),hlogs] with n hg hfits hth hlog hsave
  intro _
  obtain ⟨hn,hQ,hQU,hcn,_,hb⟩ := hg
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hn0 : 0<(n:ℝ) := by linarith
  let X : ℝ := n
  let L := 1+Real.log X
  let T := ⌊X^τ⌋₊
  change max 5 (Y₀:ℝ) ≤ (n:ℝ)^(15/16:ℝ) at hth
  change 1 ≤ Real.log X at hlog
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hp : 1 ≤ X^τ := Real.one_le_rpow hn1 hτ.le
  have hm : 1 ≤ T := (Nat.le_floor hp : 1 ≤ ⌊X^τ⌋₊)
  have hTu : (T:ℝ) ≤ X^τ := Nat.floor_le (le_trans zero_le_one hp)
  have hTl : X^τ ≤ 2*(T:ℝ) := by
    have hlt := Nat.lt_floor_add_one (X^τ)
    have hT1 : (1:ℝ)≤T := by exact_mod_cast hm
    change X^τ < T+1 at hlt
    linarith
  have hsm (Y : ℕ) (hY : (n:ℝ)^(15/16:ℝ) ≤ (Y:ℝ)) : smoothMass Y w ≤ C*(Y:ℝ)^(1-c) :=
    hY₀ Y (by exact_mod_cast ((le_max_right (5:ℝ) (Y₀:ℝ)).trans (hth.trans hY)))
  have h4 : 4 < (n:ℝ)^(15/16:ℝ) := lt_of_lt_of_le (by norm_num : (4:ℝ)<5)
    ((le_max_left (5:ℝ) (Y₀:ℝ)).trans hth)
  have hEach (j : ℕ) (hj : j ∈ range (count n)) :
      cellEnergy n (scale j) (sharp n j) ≤ K * L^2 * X^(1-τ) :=
    bound_each n j T w C c τ (by omega) hj hC hc hc1 hτ.le hτcap hτc hm hTl hTu h4
      (hQ.trans hQU) hcn hb hw hflat hend hfits hsm
  have hcN : (count n:ℝ) ≤ 5*L := count_cost n (by omega)
  have hMass : mass n ≤ 25*K*L^4*X^(1-τ) := calc
    _ ≤ (count n:ℝ) * ∑ j ∈ range (count n), K*L^2*X^(1-τ) :=
      (mass_le_blocks n).trans (mul_le_mul_of_nonneg_left (sum_le_sum hEach) (Nat.cast_nonneg _))
    _ = (count n:ℝ)^2 * (K*L^2*X^(1-τ)) := by simp [sum_const,nsmul_eq_mul]; ring
    _ ≤ (5*L)^2 * (K*L^2*X^(1-τ)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcN 2) (by positivity)
    _ = _ := by ring
  have hsmall : L^5 ≤ 32 * (d/(800*K)) * X^τ := calc
    _ ≤ (2*Real.log X)^5 := pow_le_pow_left₀ (by linarith) (by dsimp [L]; linarith) 5
    _ = 32*(Real.log X)^5 := by ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsave (by norm_num)
  change mass n * L ≤ d*X
  calc
    _ ≤ (25*K*L^4*X^(1-τ))*L := mul_le_mul_of_nonneg_right hMass (by linarith)
    _ = 25*K*L^5*X^(1-τ) := by ring
    _ ≤ 25*K*(32*(d/(800*K))*X^τ)*X^(1-τ) := by gcongr
    _ = d*X := by
      have hX : X^τ*X^(1-τ) = X := by rw [← Real.rpow_add (show 0 < X from hn0), show τ+(1-τ) = 1 by ring, Real.rpow_one]
      calc
        _ = d*(X^τ*X^(1-τ)) := by field_simp; ring
        _ = _ := by rw [hX]

namespace CharacterMean

open B13BilateralVaughanReductionProof
open DirichletCharacter

theorem ratio_bound (r P : ℕ) (hr : 0<r) (hrP : r≤P) :
    (r:ℝ)/(r.totient:ℝ) ≤ (1+Real.log P)^2 := by
  have hsum : (∑ d ∈ r.divisors, (d.totient:ℝ)) = r := by exact_mod_cast Nat.sum_totient r
  calc
    _ = ∑ d ∈ r.divisors, (d.totient:ℝ)/(r.totient:ℝ) := by rw [← sum_div, hsum]
    _ ≤ ∑ d ∈ r.divisors, 1/((r/d).totient:ℝ) := by
      apply sum_le_sum
      intro d hd
      have hdiv := Nat.dvd_of_mem_divisors hd
      have hd0 := Nat.pos_of_mem_divisors hd
      have hp := Nat.totient_super_multiplicative d (r/d)
      rw [Nat.mul_div_cancel' hdiv] at hp
      have hd' := Nat.div_pos (Nat.le_of_dvd hr hdiv) hd0
      apply (div_le_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hr)
        (by exact_mod_cast Nat.totient_pos.mpr hd')).2
      rw [one_mul]; exact_mod_cast hp
    _ = ∑ d ∈ r.divisors, 1/(d.totient:ℝ) := Nat.sum_div_divisors r (fun k => 1/(k.totient:ℝ))
    _ ≤ ∑ d ∈ Icc 1 P, 1/(d.totient:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (fun d hd => mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
        (Nat.le_of_dvd hr (Nat.dvd_of_mem_divisors hd)).trans hrP⟩) (fun _ _ _ => by positivity)
    _ ≤ _ := Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachEstermann.sum_inv_totient_le P

theorem conductor_budget (r P : ℕ) (hr : 0<r) (hrP : r≤P) :
    (∑ s ∈ Icc 1 (P/r), (r:ℝ)/((r*s).totient:ℝ)) ≤ (1+Real.log P)^4 := by
  have hφ : 0 < (r.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr
  have hlog : 0 ≤ 1 + Real.log (P:ℝ) := by
    linarith [Real.log_nonneg (by exact_mod_cast hr.trans_le hrP : (1:ℝ)≤P)]
  calc
    _ ≤ ∑ s ∈ Icc 1 (P/r), ((r:ℝ)/(r.totient:ℝ))*(1/(s.totient:ℝ)) := by
      apply sum_le_sum
      intro s hs
      have hs' : 0 < (s.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hs).1
      rw [div_mul_div_comm, mul_one]
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hφ hs')
      exact_mod_cast Nat.totient_super_multiplicative r s
    _ ≤ ((r:ℝ)/(r.totient:ℝ))*(1+Real.log P)^2 := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans (b := ∑ k ∈ Icc 1 P, 1/(k.totient:ℝ)) (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) ?_
      · exact Icc_subset_Icc le_rfl (Nat.div_le_self P r)
      · exact Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachEstermann.sum_inv_totient_le P
    _ ≤ _ := by
      calc
        _ ≤ (1+Real.log P)^2*(1+Real.log P)^2 := mul_le_mul_of_nonneg_right (ratio_bound r P hr hrP) (sq_nonneg _)
        _ = _ := by ring

noncomputable def mix {q : ℕ} [NeZero q] (z : DirichletCharacter ℂ q → ℂ) (a : ZMod q) : ℂ :=
  (∑ χ : DirichletCharacter ℂ q, (gaussSum χ⁻¹ ZMod.stdAddChar * z χ) * χ a)/(q.totient:ℂ)

theorem mix_energy {q : ℕ} [NeZero q] (z : DirichletCharacter ℂ q → ℂ) :
    (∑ a : ZMod q, ‖mix z a‖^2) ≤
      (∑ χ : DirichletCharacter ℂ q, (χ.conductor:ℝ)*‖z χ‖^2)/(q.totient:ℝ) := by
  have hφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hp := DyadicMixedB4DualCharacter.dual_parseval
    (univ : Finset (DirichletCharacter ℂ q)) (fun χ => gaussSum χ⁻¹ ZMod.stdAddChar * z χ)
  have hτ (χ : DirichletCharacter ℂ q) : ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 ≤ (χ.conductor:ℝ) := by
    have h := DyadicMixedB4CharacterFactorBound.norm_dirichlet_gauss_standard χ⁻¹
    rw [DirichletCharacter.conductor_inv] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt (Nat.cast_nonneg _))
  simp only [mix, norm_div, Complex.norm_natCast, div_pow, ← sum_div]
  rw [hp]
  apply (div_le_div_iff₀ (sq_pos_of_pos hφ) hφ).2
  rw [mul_comm ((q.totient:ℝ)*_), ← mul_assoc, ← sq]
  rw [mul_comm (∑ χ : DirichletCharacter ℂ q, (χ.conductor:ℝ)*‖z χ‖^2) _]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply sum_le_sum
  intro χ _
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (hτ χ) (sq_nonneg _)

theorem wave_expansion {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (x : ZMod q) :
    (if IsUnit x then ZMod.stdAddChar ((a : ZMod q)*x) else 0) =
      mix (fun χ : DirichletCharacter ℂ q => χ x) (a:ZMod q) := by
  classical
  by_cases hx : IsUnit x
  · rw [ite_eq_left hx, mix]
    let F (t : (ZMod q)ˣ) := ZMod.stdAddChar ((a : ZMod q)*(t:ZMod q))
    have he := DyadicMixedB4RamanujanCharacters.unit_character_expansion F hx.unit
    change ZMod.stdAddChar ((a:ZMod q)*(hx.unit:ZMod q)) = _ at he
    rw [hx.unit_spec] at he
    refine he.trans ?_
    congr 1
    apply sum_congr rfl
    intro χ _
    have hsum := DyadicMixedB4RamanujanCharacters.unit_twisted_gauss χ a 1
    simp only [Units.val_one, mul_one, map_one] at hsum
    calc
      _ = (χ (a:ZMod q)*gaussSum χ⁻¹ ZMod.stdAddChar)*χ x := congrArg (fun t : ℂ => t*χ x) hsum
      _ = _ := by ring
  · simp [hx,mix,fun χ : DirichletCharacter ℂ q => χ.map_nonunit hx]

noncomputable def principal {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := if χ=1 then 1 else 0

theorem mix_principal {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) :
    mix principal (a : ZMod q) = amp q := by
  have hu := BombieriVinogradov.LargeSieve.sum_units_eq_sum_residues (1 : DirichletCharacter ℂ q)
    (fun u => ZMod.stdAddChar u)
  rw [Subsingleton.elim (BombieriVinogradov.LargeSieve.characterReductionUnitFintype q) (inferInstance : Fintype (ZMod q)ˣ)] at hu
  have hτ : gaussSum (1 : DirichletCharacter ℂ q) ZMod.stdAddChar =
      ∑ u : (ZMod q)ˣ, ZMod.stdAddChar (u:ZMod q) := by
    simpa only [gaussSum, MulChar.one_apply_coe, one_mul] using hu.symm
  calc
    _ = gaussSum (1 : DirichletCharacter ℂ q) ZMod.stdAddChar / (q.totient:ℂ) := by
      simp [mix,principal,mul_ite,ite_mul,MulChar.one_apply_coe]
    _ = GoldbachGRHWindow.additiveModel q 1 := by simp only [hτ,GoldbachGRHWindow.additiveModel,one_mul]
    _ = _ := GoldbachGRHWindow.additiveModel_eq_moebius 1 isUnit_one

theorem mix_sub {q : ℕ} [NeZero q] (z y : DirichletCharacter ℂ q → ℂ) (a : ZMod q) :
    mix (fun χ => z χ - y χ) a = mix z a - mix y a := by
  simp only [mix,mul_sub,sub_mul,sum_sub_distrib,sub_div]

theorem mix_smul {q : ℕ} [NeZero q] (c : ℂ) (z : DirichletCharacter ℂ q → ℂ) (a : ZMod q) :
    mix (fun χ => c*z χ) a = c * mix z a := by
  unfold mix
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact sum_congr rfl (fun χ _ => by ring)

theorem mix_finset {ι : Type*} {q : ℕ} [NeZero q] (s : Finset ι)
    (f : ι → DirichletCharacter ℂ q → ℂ) (a : ZMod q) :
    mix (fun χ => ∑ k ∈ s, f k χ) a = ∑ k ∈ s, mix (f k) a := by
  unfold mix
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_div]
  rw [Finset.sum_comm]

noncomputable def twist {q : ℕ} (Y : ℕ) (b : ℕ → ℂ) (v : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ k ∈ range (Y+1), (b k * phase ((k:ℝ)*v)) * ((primeWeight k:ℂ)*χ (k:ZMod q) - principal χ)

theorem residual_at (Y q a : ℕ) [NeZero q] (b : ℕ → ℂ) (v : ℝ) :
    residual Y b (q,a) v = ∑ k ∈ range (Y+1), (b k * phase ((k:ℝ)*v)) *
      ((primeWeight k:ℂ)*ZMod.stdAddChar ((a:ZMod q)*(k:ZMod q)) - amp q) := by
  apply sum_congr rfl
  intro k _
  rw [GoldbachGRHWindow.stdAddChar_nat_pair, mul_add, GoldbachFourthMoment.phase_add]
  have he : phase ((k:ℝ)*center (q,a)) = phase ((a:ℝ)*k/q) := by congr 1; unfold center; ring
  change b k * ((primeWeight k:ℂ) * (phase _ * phase _) - amp q * phase _) =
      _ * ((primeWeight k:ℂ)*phase _ - amp q)
  rw [he]; ring

theorem residual_minus_mix (Y q a : ℕ) [NeZero q] (ha : a.Coprime q)
    (b : ℕ → ℂ) (hw : ∀ k, ‖b k‖ ≤ 1) (v : ℝ) :
    ‖residual Y b (q,a) v - mix (twist (q:=q) Y b v) (a:ZMod q)‖ ≤ Real.log (q:ℝ) := by
  have ha' := (ZMod.isUnit_iff_coprime a q).2 ha
  have hpr := mix_principal ha'.unit
  rw [ha'.unit_spec] at hpr
  have hterm (k : ℕ) : mix (fun χ : DirichletCharacter ℂ q =>
      (primeWeight k:ℂ)*χ (k:ZMod q)-principal χ) (a:ZMod q) =
      (primeWeight k:ℂ)*(if IsUnit (k:ZMod q) then ZMod.stdAddChar ((a:ZMod q)*(k:ZMod q)) else 0) - amp q := by
    have hx := wave_expansion ha'.unit (k : ZMod q)
    rw [ha'.unit_spec] at hx
    rw [mix_sub,mix_smul,hpr,hx]
  rw [residual_at]
  unfold twist
  rw [mix_finset]
  simp_rw [mix_smul,hterm]
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply (norm_sum_le _ _).trans
  have hm := GoldbachGRHWindow.primeLog_nonunit_mass_le (q:=q) (range (Y+1))
  rw [sum_filter] at hm
  apply le_trans _ hm
  apply sum_le_sum
  intro k _
  by_cases hk : IsUnit (k:ZMod q)
  · simp [hk]
  · have hphi : ‖phase ((k:ℝ)*v)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hadd : ‖ZMod.stdAddChar ((a:ZMod q)*(k:ZMod q))‖ = 1 := by
      rw [GoldbachGRHWindow.stdAddChar_nat_pair]; exact Complex.norm_exp_ofReal_mul_I _
    change _ ≤ (if ¬IsUnit (k:ZMod q) then ‖(primeWeight k:ℂ)‖ else 0)
    simp only [hk, ite_false, not_false_eq_true, ite_true, mul_zero, zero_sub, sub_neg_eq_add,
      sub_add_cancel, norm_mul,hphi,hadd,mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw k)

theorem change_twist {r q : ℕ} [NeZero q] (d : r ∣ q) (χ : DirichletCharacter ℂ r)
    (Y : ℕ) (b : ℕ → ℂ) (hw : ∀ k, ‖b k‖ ≤ 1) (v : ℝ) :
    ‖twist Y b v (changeLevel d χ) - twist Y b v χ‖ ≤ Real.log (q:ℝ) := by
  have hmain : principal (changeLevel d χ) = principal χ := by simp [principal]
  unfold twist
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, hmain, sub_sub_sub_cancel_right, ← mul_sub]
  apply (norm_sum_le _ _).trans
  have hm := GoldbachGRHWindow.primeLog_nonunit_mass_le (q:=q) (range (Y+1))
  rw [sum_filter] at hm
  apply le_trans _ hm
  apply sum_le_sum
  intro k _
  by_cases hk : IsUnit (k:ZMod q)
  · have h := changeLevel_eq_cast_of_dvd' χ d (Nat.isCoprime_iff_coprime.mpr ((ZMod.isUnit_iff_coprime k q).mp hk))
    simp only [Int.cast_natCast] at h
    simp [hk,h]
  · have he := (changeLevel d χ).map_nonunit hk
    have hphase : ‖phase ((k:ℝ)*v)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    change _ ≤ (if ¬IsUnit (k:ZMod q) then ‖(primeWeight k:ℂ)‖ else 0)
    simp only [hk, not_false_eq_true, ite_true, he, zero_sub, norm_mul, norm_neg, hphase, mul_one]
    calc
      _ ≤ 1 * (‖(primeWeight k:ℂ)‖ * 1) := by gcongr <;> first | exact hw k | exact χ.norm_le_one _
      _ = _ := by ring

theorem prime_twist_error {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (Y : ℕ) (b : ℕ → ℂ) (hw : ∀ k, ‖b k‖ ≤ 1) (v : ℝ) :
    ‖twist Y b v χ - twist Y b v χ.primitiveCharacter‖ ≤ Real.log (q:ℝ) := by
  simpa only [changeLevel_primitiveCharacter] using
    change_twist χ.conductor_dvd_level χ.primitiveCharacter Y b hw v

private theorem sq_from_norm_error (x y : ℂ) (E : ℝ) (he : ‖x-y‖ ≤ E) :
    ‖x‖^2 ≤ 2*‖y‖^2 + 2*E^2 := by
  have hn : ‖x‖ ≤ E + ‖y‖ := calc
    _ = ‖(x-y)+y‖ := by rw [sub_add_cancel]
    _ ≤ ‖x-y‖ + ‖y‖ := norm_add_le ..
    _ ≤ _ := add_le_add he le_rfl
  have hp := pow_le_pow_left₀ (norm_nonneg _) hn 2
  nlinarith only [hp,sq_nonneg (E-‖y‖)]

noncomputable def primitiveRow (q Y : ℕ) [NeZero q] (b : ℕ → ℂ) (v : ℝ) : ℝ :=
  (∑ χ : DirichletCharacter ℂ q, (χ.conductor:ℝ) * ‖twist Y b v χ.primitiveCharacter‖^2) / q.totient

theorem reduced_row (q Y : ℕ) [NeZero q] (b : ℕ → ℂ) (hw : ∀ k, ‖b k‖ ≤ 1) (v : ℝ) :
    (∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q), ‖residual Y b (q,a) v‖^2) ≤
      8*primitiveRow q Y b v + 12*(q:ℝ)*(Real.log q)^2 := by
  let L := Real.log (q:ℝ)
  let F : DirichletCharacter ℂ q → ℂ := twist Y b v
  let A := (range (q+1)).filter (fun a => a.Coprime q)
  let M (a : ZMod q) := ‖mix F a‖^2
  have hφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hnum := GoldbachGRHArcs.sum_numerators_le_real q M (fun a => sq_nonneg _)
  have hc (χ : DirichletCharacter ℂ q) : (χ.conductor:ℝ)*‖F χ‖^2 ≤
      2*((χ.conductor:ℝ)*‖twist Y b v χ.primitiveCharacter‖^2) + 2*(q:ℝ)*L^2 := by
    have hd : (χ.conductor:ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
    have hsq := sq_from_norm_error _ _ L (prime_twist_error χ Y b hw v)
    have hs := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg χ.conductor : 0 ≤ (_:ℝ))
    have hL := mul_le_mul_of_nonneg_right hd (sq_nonneg L)
    dsimp only [F]
    linarith only [hs,hL]
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
  have hsum := sum_le_sum (s:=univ) (fun χ _ => hc χ)
  rw [sum_add_distrib, ← Finset.mul_sum, sum_const, card_univ,hcard,nsmul_eq_mul] at hsum
  have hmix : (∑ a : ZMod q, M a) ≤ 2*primitiveRow q Y b v + 2*(q:ℝ)*L^2 := by
    apply (mix_energy F).trans
    rw [primitiveRow, div_le_iff₀ hφ]
    field_simp at *
    linarith only [hsum]
  have har (a : ℕ) (ha : a ∈ A) : ‖residual Y b (q,a) v‖^2 ≤ 2*M (a:ZMod q) + 2*L^2 :=
    sq_from_norm_error _ _ L (residual_minus_mix Y q a (mem_filter.mp ha).2 b hw v)
  have hA : (A.card:ℝ) ≤ (q:ℝ)+1 := by exact_mod_cast ((card_filter_le ..).trans_eq (card_range (q+1)))
  have hg := sum_le_sum har
  rw [sum_add_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul] at hg
  have hx := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ 2*L^2)
  have hy := mul_le_mul_of_nonneg_right hq (sq_nonneg L)
  change _ ≤ 8*primitiveRow q Y b v + 12*(q:ℝ)*L^2
  change (∑ a ∈ A, M (a:ZMod q)) ≤ 2*∑ a : ZMod q, M a at hnum
  change (∑ a ∈ A, ‖residual Y b (q,a) v‖^2) ≤ _
  linarith only [hg,hnum,hmix,hx,hy]

open BombieriVinogradov.LargeSieve (primitiveCharacters)

noncomputable def primDensity (r Y : ℕ) (b : ℕ → ℂ) (v : ℝ) : ℝ :=
  ∑ ψ ∈ primitiveCharacters r, ‖twist Y b v ψ‖^2

theorem primDensity_nonneg (r Y : ℕ) (b : ℕ → ℂ) (v : ℝ) : 0≤primDensity r Y b v :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem primDensity_cont (r Y : ℕ) (b : ℕ → ℂ) : Continuous (primDensity r Y b) := by
  unfold primDensity twist phase; fun_prop

private theorem principal_primitive {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    principal χ.primitiveCharacter = principal χ := by
  have hiff : χ.primitiveCharacter = 1 ↔ χ = 1 := by
    simpa only [changeLevel_primitiveCharacter] using
      (changeLevel_eq_one_iff (χ:=χ.primitiveCharacter) χ.conductor_dvd_level).symm
  by_cases h : χ=1
  · simp [principal,h,hiff.mpr h]
  · simp [principal,h,mt hiff.mp h]

private theorem prim_twist_lift {r q : ℕ} [NeZero r] [NeZero q] (d : r ∣ q)
    (ψ : DirichletCharacter ℂ r) (hψ : ψ.IsPrimitive) (Y : ℕ) (b : ℕ → ℂ) (v : ℝ) :
    twist Y b v (changeLevel d ψ).primitiveCharacter = twist Y b v ψ := by
  unfold twist
  apply sum_congr rfl
  intro k _
  have hi := DyadicMixedB4PrimitiveExpansion.primitiveCharacter_of_lift_at d hψ k
  rw [hi, principal_primitive,principal,principal,changeLevel_eq_one_iff]

theorem row_eq_divisors (q Y : ℕ) [NeZero q] (b : ℕ → ℂ) (v : ℝ) :
    primitiveRow q Y b v =
      ∑ r ∈ q.divisors, (r:ℝ)/(q.totient:ℝ)*primDensity r Y b v := by
  unfold primitiveRow
  rw [DyadicMixedB4ConductorPartition.sum_conductor_partition]
  rw [Finset.sum_div, ← Finset.sum_attach q.divisors (fun r => (r:ℝ)/(q.totient:ℝ)*primDensity r Y b v)]
  apply sum_congr rfl
  intro r _
  let d := (Nat.mem_divisors.mp r.property).1
  let : NeZero r.1 := ⟨(Nat.pos_of_mem_divisors r.property).ne'⟩
  unfold primDensity
  rw [Finset.sum_div, Finset.mul_sum]
  apply sum_congr rfl
  intro ψ hψ
  have hp : ψ.IsPrimitive := (mem_filter.mp hψ).2
  rw [prim_twist_lift d ψ hp, DirichletCharacter.conductor_changeLevel, hp]
  ring

theorem lift_budget (r P : ℕ) (hr : 0<r) (hrP : r≤P) :
    (∑ q ∈ (Icc 1 P).filter (fun q => r ∣ q), (r:ℝ)/(q.totient:ℝ)) ≤ (1+Real.log P)^4 := by
  apply le_trans _ (conductor_budget r P hr hrP)
  apply le_of_eq
  symm
  apply sum_bij (fun s _ => r*s)
  · intro s hs
    obtain ⟨hs1,hsP⟩ := mem_Icc.mp hs
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hr hs1, by
      simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hr).mp hsP⟩, Nat.dvd_mul_right r s⟩
  · intro s hs t ht he; exact Nat.eq_of_mul_eq_mul_left hr he
  · intro q hq
    obtain ⟨hqP,hd⟩ := mem_filter.mp hq
    obtain ⟨hq1,hq₂⟩ := mem_Icc.mp hqP
    refine ⟨q/r, mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hq1 hd) hr,Nat.div_le_div_right hq₂⟩,
      Nat.mul_div_cancel' hd⟩
  · intro s hs; rfl

theorem divisor_budget (P : ℕ) (F : ℕ → ℝ) (hF : ∀ r, 0≤F r) :
    (∑ q ∈ Icc 1 P, ∑ r ∈ q.divisors, (r:ℝ)/(q.totient:ℝ)*F r) ≤
    (1+Real.log P)^4 * ∑ r ∈ Icc 1 P, F r := by
  let S := Icc 1 P
  have eqD (q : ℕ) (hq : q ∈ S) : q.divisors = S.filter (fun r => r ∣ q) := by
    ext r
    constructor
    · intro hr
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hr,
        (Nat.le_of_dvd (mem_Icc.mp hq).1 (Nat.dvd_of_mem_divisors hr)).trans (mem_Icc.mp hq).2⟩,
        Nat.dvd_of_mem_divisors hr⟩
    · intro hr
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hr).2,(show 0 < q from (mem_Icc.mp hq).1).ne'⟩
  calc
    _ = ∑ q ∈ S, ∑ r ∈ S, if r ∣ q then (r:ℝ)/(q.totient:ℝ)*F r else 0 := by
      apply sum_congr rfl
      intro q hq
      rw [eqD q hq,sum_filter]
    _ = ∑ r ∈ S, (∑ q ∈ S.filter (fun q => r ∣ q), (r:ℝ)/(q.totient:ℝ))*F r := by
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      rw [sum_mul,sum_filter]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro r hr
      exact mul_le_mul_of_nonneg_right (lift_budget r P (mem_Icc.mp hr).1 (mem_Icc.mp hr).2) (hF r)

noncomputable def primArc (r Y : ℕ) (b : ℕ → ℂ) : ℝ :=
  ∫ v in (-(wideRadius Y r))..(wideRadius Y r), primDensity r Y b v

noncomputable def primitiveMass (Y : ℕ) (w : ℝ → ℂ) : ℝ :=
  ∑ r ∈ Icc 1 ⌊(Y:ℝ)^(11/30:ℝ)⌋₊, primArc r Y (fun k => w ((k:ℝ)/Y))

private theorem arc_nonneg (r Y : ℕ) (b : ℕ → ℂ) : 0≤primArc r Y b := by
  have hR : 0≤wideRadius Y r := by unfold wideRadius; positivity
  exact intervalIntegral.integral_nonneg (by linarith) (fun t _ => primDensity_nonneg ..)

private theorem row_integral (q Y : ℕ) [NeZero q] (hy : 0<Y) (b : ℕ → ℂ)
    (hw : ∀ k, ‖b k‖ ≤ 1) :
    (∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
      ∫ v in (-(wideRadius Y q))..(wideRadius Y q), ‖residual Y b (q,a) v‖^2) ≤
      8*(∑ r ∈ q.divisors,(r:ℝ)/(q.totient:ℝ)*primArc r Y b) +
        24*(Y:ℝ)^(11/30:ℝ)/Y*(Real.log q)^2 := by
  let R := wideRadius Y q
  let S := (range (q+1)).filter (fun a => a.Coprime q)
  let W (r : ℕ) : ℝ := (r:ℝ)/(q.totient:ℝ)
  have hR : 0 ≤ R := by unfold R wideRadius; positivity
  have hc (a : ℕ) : Continuous (fun v => ‖residual Y b (q,a) v‖^2) := by unfold residual phase; fun_prop
  have hi (r : ℕ) : IntervalIntegrable (fun v => W r * primDensity r Y b v) volume (-R) R :=
    (continuous_const.mul (primDensity_cont r Y b)).intervalIntegrable _ _
  have csum : Continuous (fun v => ∑ r ∈ q.divisors, W r * primDensity r Y b v) :=
    continuous_finsetSum _ (fun r _ => continuous_const.mul (primDensity_cont r Y b))
  have hs (r : ℕ) (hr : r ∈ q.divisors) :
      (∫ v in (-R)..R, primDensity r Y b v) ≤ primArc r Y b := by
    have hr0 := Nat.pos_of_mem_divisors hr
    have hle := Nat.le_of_dvd (NeZero.pos q) (Nat.dvd_of_mem_divisors hr)
    have hrR : R ≤ wideRadius Y r := by
      unfold R wideRadius
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg _)
    exact intervalIntegral.integral_mono_interval (neg_le_neg hrR) (by linarith) hrR
      (.of_forall fun t => primDensity_nonneg ..) ((primDensity_cont ..).intervalIntegrable _ _)
  have hn (v : ℝ) := reduced_row q Y b hw v
  simp_rw [row_eq_divisors] at hn
  change (∑ a ∈ S, ∫ v in (-R)..R, ‖residual Y b (q,a) v‖^2) ≤ _
  rw [← intervalIntegral.integral_finsetSum (fun a _ => (hc a).intervalIntegrable _ _)]
  calc
    _ ≤ ∫ v in (-R)..R, 8*(∑ r ∈ q.divisors, W r*primDensity r Y b v) + 12*q*(Real.log q)^2 := by
      apply intervalIntegral.integral_mono_on (by linarith) (by apply Continuous.intervalIntegrable; fun_prop)
        ((continuous_const.mul csum).add continuous_const |>.intervalIntegrable _ _)
      exact fun v _ => hn v
    _ = 8*(∑ r ∈ q.divisors, W r * ∫ v in (-R)..R, primDensity r Y b v) +
        24*(Y:ℝ)^(11/30:ℝ)/Y*(Real.log q)^2 := by
      rw [intervalIntegral.integral_add ((csum.intervalIntegrable _ _).const_mul _)
        intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun r _ => hi r)]
      simp only [intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]
      congr 1
      unfold R wideRadius
      have hq : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
      have hY : (Y:ℝ) ≠ 0 := by exact_mod_cast hy.ne'
      field_simp; ring
    _ ≤ _ := by
      apply add_le_add _ le_rfl
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum (fun r hr => mul_le_mul_of_nonneg_left (hs r hr) (by dsimp [W]; positivity))

theorem smoothMass_le_primitive (Y : ℕ) (hY : 0<Y) (w : ℝ → ℂ) (hw : ∀ t, ‖w t‖ ≤ 1) :
    let P := ⌊(Y:ℝ)^(11/30:ℝ)⌋₊
    smoothMass Y w ≤ 8*(1+Real.log P)^4 * primitiveMass Y w +
      (P:ℝ)*(24*(Y:ℝ)^(11/30:ℝ)/Y)*(Real.log P)^2 := by
  let P := ⌊(Y:ℝ)^(11/30:ℝ)⌋₊
  let b (k : ℕ) := w ((k:ℝ)/Y)
  change smoothMass Y w ≤ 8*(1+Real.log P)^4 * primitiveMass Y w +
    (P:ℝ)*(24*(Y:ℝ)^(11/30:ℝ)/Y)*(Real.log P)^2
  unfold smoothMass
  rw [GoldbachGRHArcs.sum_centers_eq]
  have hj (q : ℕ) (hq : q ∈ Icc 1 P) :
      (∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
        ∫ v in (-(wideRadius Y q))..(wideRadius Y q), ‖residual Y b (q,a) v‖^2) ≤
      8*(∑ r ∈ q.divisors, (r:ℝ)/(q.totient:ℝ)*primArc r Y b) +
        24*(Y:ℝ)^(11/30:ℝ)/Y*(Real.log P)^2 := by
    have hq0 : 0<q := (mem_Icc.mp hq).1
    let : NeZero q := ⟨hq0.ne'⟩
    apply (row_integral q Y hY b (fun k => hw _)).trans
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hq0))
      (Real.log_le_log (by exact_mod_cast hq0) (by exact_mod_cast (mem_Icc.mp hq).2)) 2
  refine (sum_le_sum hj).trans ?_
  rw [sum_add_distrib, ← Finset.mul_sum, sum_const, Nat.card_Icc, nsmul_eq_mul]
  simp only [Nat.add_sub_cancel]
  have hd := divisor_budget P (fun r => primArc r Y b) (fun r => arc_nonneg r Y b)
  dsimp only [primitiveMass]
  change 8*_+(P:ℝ)*_ ≤ 8*(1+Real.log P)^4*(∑ r ∈ Icc 1 P, primArc r Y b) + _
  linarith only [hd]

def PrimitiveEstimate : Prop :=
  ∃ (w : ℝ → ℂ) (C c : ℝ), 0 < C ∧ 0 < c ∧ c ≤ 1 ∧
    (∀ t, ‖w t‖ ≤ 1) ∧ (∀ t ∈ Set.Icc (1/4:ℝ) (1/2), w t = 1) ∧ w 1 = 0 ∧
    ∀ᶠ Y : ℕ in atTop, primitiveMass Y w ≤ C*(Y:ℝ)^(1-c)

theorem of_primitive (h : PrimitiveEstimate) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n ≥ N, Even n → -(e*(n:ℝ)) ≤ (band n).re := by
  apply of_smooth
  obtain ⟨w,C,c,hC,hc,hc1,hw,hflat,hend,hE⟩ := h
  have hc2 : 0 < c/2 := by positivity
  refine ⟨w,128*C+24,c/2,by positivity,hc2,by linarith,hw,hflat,hend,?_⟩
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hE,eventually_ge_atTop (1:ℕ),ht.eventually (eventually_ge_atTop (1:ℝ)),
    GoldbachGRHBudget.eventually_log_pow_le 4 (c/2) 1 hc2 (by norm_num),
    GoldbachGRHBudget.eventually_log_pow_le 2 (1/2) 1 (by norm_num) (by norm_num)]
    with Y hY hY1 hL h₄ h₂
  let X : ℝ := Y
  let P := ⌊X^(11/30:ℝ)⌋₊
  have hx : 1≤X := by dsimp [X]; exact_mod_cast hY1
  have hx0 : 0<X := by linarith
  have hP1 : 1≤P := Nat.le_floor (Real.one_le_rpow hx (by norm_num))
  have hP : (P:ℝ) ≤ X^(11/30:ℝ) := Nat.floor_le (Real.rpow_nonneg hx0.le _)
  have hPX : (P:ℝ)≤X := hP.trans (by
    simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (11/30:ℝ)≤1)))
  have hLP : Real.log (P:ℝ) ≤ Real.log X := Real.log_le_log (by exact_mod_cast hP1) hPX
  have hl0 : 0≤Real.log (P:ℝ) := Real.log_nonneg (by exact_mod_cast hP1)
  change 1≤Real.log X at hL
  have hl : (1+Real.log (P:ℝ))^4 ≤ 16*X^(c/2) := calc
    _ ≤ (2*Real.log X)^4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    _ = 16*(Real.log X)^4 := by ring
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_left h₄ (by norm_num : (0:ℝ)≤16)
  have he : (P:ℝ)*(24*X^(11/30:ℝ)/X) ≤ 24 := by
    have hh : X^(11/30:ℝ)*X^(11/30:ℝ) ≤ X := by
      rw [← Real.rpow_add hx0]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (11/30+11/30:ℝ)≤1)
    rw [← mul_div_assoc,div_le_iff₀ hx0]
    linarith only [hh, mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg hx0.le (11/30:ℝ))]
  have hlog2 : (Real.log (P:ℝ))^2 ≤ X^(1-c/2) :=
    (pow_le_pow_left₀ hl0 hLP 2).trans ((by simpa only [one_mul] using h₂ :
      (Real.log X)^2 ≤ X^(1/2:ℝ)).trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith)))
  have hleft : 8*(1+Real.log (P:ℝ))^4 * primitiveMass Y w ≤ 128*C*X^(1-c/2) := calc
    _ ≤ 8*(16*X^(c/2))*(C*X^(1-c)) :=
      (mul_le_mul_of_nonneg_left hY (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hl]) (by positivity))
    _ = 128*C*X^(c/2+(1-c)) := by rw [Real.rpow_add hx0]; ring
    _ = _ := by ring_nf
  have hr := mul_le_mul he hlog2 (sq_nonneg (Real.log (P:ℝ))) (by norm_num)
  have hmain := smoothMass_le_primitive Y hY1 w hw
  change smoothMass Y w ≤ 8*(1+Real.log (P:ℝ))^4*primitiveMass Y w+
    (P:ℝ)*(24*X^(11/30:ℝ)/X)*(Real.log (P:ℝ))^2 at hmain
  change smoothMass Y w ≤ (128*C+24)*X^(1-c/2)
  linarith only [hmain,hleft,hr]

noncomputable def vmTwist {q : ℕ} (Y : ℕ) (b : ℕ → ℂ) (v : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ k ∈ range (Y+1), (b k*phase ((k:ℝ)*v)) *
    ((ArithmeticFunction.vonMangoldt k:ℂ)*χ (k:ZMod q)-principal χ)

theorem remove_powers {q : ℕ} [NeZero q] (Y : ℕ) (hY : 1≤Y) (b : ℕ → ℂ)
    (hw : ∀ k, ‖b k‖ ≤ 1) (v : ℝ) (χ : DirichletCharacter ℂ q) :
    ‖twist Y b v χ - vmTwist Y b v χ‖ ≤ 2*Real.sqrt (Y:ℝ)*Real.log Y := by
  let Λ := ArithmeticFunction.vonMangoldt
  have hnorm (k : ℕ) : ‖(primeWeight k:ℂ)-(Λ k:ℂ)‖ = Λ k-primeWeight k := by
    have hle : primeWeight k ≤ Λ k := by
      by_cases hp : k.Prime
      · simp [primeWeight,hp,Λ,ArithmeticFunction.vonMangoldt_apply_prime hp]
      · simp [primeWeight,hp,Λ]
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hle)]
    ring
  have hpsi : (∑ k ∈ range (Y+1), Λ k) = Chebyshev.psi Y := by
    rw [Chebyshev.psi_eq_sum_Icc,Nat.floor_natCast]
    congr 1; ext k; simp
  have htheta : (∑ k ∈ range (Y+1), primeWeight k) = Chebyshev.theta Y := by
    rw [Chebyshev.theta_eq_sum_Icc,Nat.floor_natCast,sum_filter]
    congr 1; ext k; simp
  unfold twist vmTwist
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub,sub_sub_sub_cancel_right,← sub_mul]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ k ∈ range (Y+1), (Λ k - primeWeight k) := by
      apply sum_le_sum
      intro k _
      have hp : ‖phase ((k:ℝ)*v)‖=1 := Complex.norm_exp_ofReal_mul_I _
      simp only [norm_mul,hp,mul_one]
      change ‖b k‖ * (‖(primeWeight k:ℂ)-(Λ k:ℂ)‖*‖χ (k:ZMod q)‖) ≤ _
      calc
        _ ≤ 1*(‖(primeWeight k:ℂ)-(Λ k:ℂ)‖*1) := by gcongr <;> first | exact hw k | exact χ.norm_le_one _
        _ = _ := by rw [one_mul,mul_one,hnorm]
    _ = Chebyshev.psi Y - Chebyshev.theta Y := by rw [sum_sub_distrib,hpsi,htheta]
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hY)

noncomputable def vmDensity (r Y : ℕ) (b : ℕ → ℂ) (v : ℝ) : ℝ :=
  ∑ χ ∈ primitiveCharacters r, ‖vmTwist Y b v χ‖^2

noncomputable def vmMass (Y : ℕ) (w : ℝ → ℂ) : ℝ :=
  ∑ r ∈ Icc 1 ⌊(Y:ℝ)^(11/30:ℝ)⌋₊, ∫ v in (-(wideRadius Y r))..(wideRadius Y r),
    vmDensity r Y (fun k => w ((k:ℝ)/Y)) v

theorem primitiveMass_le_vm (Y : ℕ) (hY : 0<Y) (w : ℝ → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1) :
    primitiveMass Y w ≤ 2*vmMass Y w + 16*(Y:ℝ)^(11/15:ℝ)*(Real.log Y)^2 := by
  let D := (Y:ℝ)^(11/30:ℝ)
  let P := ⌊D⌋₊
  let b (k : ℕ) := w ((k:ℝ)/Y)
  have hYr : 0 < (Y:ℝ) := by exact_mod_cast hY
  have hrow (r : ℕ) (hr : r ∈ Icc 1 P) (v : ℝ) :
      primDensity r Y b v ≤ 2*vmDensity r Y b v + (r:ℝ)*(8*Y*(Real.log Y)^2) := by
    have hr0 : 0<r := (mem_Icc.mp hr).1
    let : NeZero r := ⟨hr0.ne'⟩
    have hchar (χ : DirichletCharacter ℂ r) : ‖twist Y b v χ‖^2 ≤
        2*‖vmTwist Y b v χ‖^2 + 8*Y*(Real.log Y)^2 := by
      have ht := sq_from_norm_error _ _ _ (remove_powers Y hY b (fun k => hw _) v χ)
      rw [mul_pow, mul_pow, Real.sq_sqrt hYr.le] at ht
      linarith only [ht]
    have hc : (primitiveCharacters r).card ≤ r := by
      calc
        _ ≤ Fintype.card (DirichletCharacter ℂ r) := Finset.card_le_univ _
        _ = r.totient := by rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r]
        _ ≤ _ := Nat.totient_le _
    unfold primDensity vmDensity
    refine (sum_le_sum (s:=primitiveCharacters r) (fun χ _ => hchar χ)).trans ?_
    rw [sum_add_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))
  have hloc (r : ℕ) (hr : r ∈ Icc 1 P) :
      primArc r Y b ≤ 2*(∫ v in (-(wideRadius Y r))..(wideRadius Y r), vmDensity r Y b v)
        + 16*D*(Real.log Y)^2 := by
    have hr0 : 0<(r:ℝ) := by exact_mod_cast (mem_Icc.mp hr).1
    have hR : 0≤wideRadius Y r := by unfold wideRadius; positivity
    have hc : Continuous (vmDensity r Y b) := by unfold vmDensity vmTwist phase; fun_prop
    unfold primArc
    calc
      _ ≤ ∫ v in (-(wideRadius Y r))..(wideRadius Y r),
          2*vmDensity r Y b v + (r:ℝ)*(8*Y*(Real.log Y)^2) := by
        apply intervalIntegral.integral_mono_on (by linarith) ((primDensity_cont ..).intervalIntegrable _ _)
          ((continuous_const.mul hc).add continuous_const |>.intervalIntegrable _ _)
        exact fun v _ => hrow r hr v
      _ = _ := by
        rw [intervalIntegral.integral_add ((hc.intervalIntegrable _ _).const_mul _) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
        congr 1; unfold wideRadius D; field_simp; ring
  unfold primitiveMass vmMass
  refine (sum_le_sum hloc).trans ?_
  rw [sum_add_distrib, ← Finset.mul_sum, sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  apply add_le_add le_rfl
  have hD : 0≤D := Real.rpow_nonneg hYr.le _
  have hP : (P:ℝ)≤D := Nat.floor_le hD
  have heq : D*D = (Y:ℝ)^(11/15:ℝ) := by unfold D; rw [← Real.rpow_add hYr]; norm_num
  have hstep := mul_le_mul_of_nonneg_right hP (by positivity : 0≤16*D*(Real.log Y)^2)
  calc
    _ ≤ D*(16*D*(Real.log Y)^2) := hstep
    _ = _ := by rw [← heq]; ring

def VonMangoldtEstimate : Prop :=
  ∃ (w : ℝ → ℂ) (C c : ℝ), 0 < C ∧ 0 < c ∧ c ≤ 1 ∧
    (∀ t, ‖w t‖ ≤ 1) ∧ (∀ t ∈ Set.Icc (1/4:ℝ) (1/2), w t=1) ∧ w 1=0 ∧
    ∀ᶠ Y : ℕ in atTop, vmMass Y w ≤ C*(Y:ℝ)^(1-c)

theorem of_vm (h : VonMangoldtEstimate) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n ≥ N, Even n → -(e*(n:ℝ)) ≤ (band n).re := by
  apply of_primitive
  obtain ⟨w,C,c,hC,hc,hc1,hw,hflat,hend,hvm⟩ := h
  let δ : ℝ := min c (1/10)
  have hδ : 0<δ := by unfold δ; positivity
  have hdc : δ≤c := min_le_left _ _
  have hd10 : δ≤1/10 := min_le_right _ _
  refine ⟨w,2*C+16,δ,by positivity,hδ,by linarith,hw,hflat,hend,?_⟩
  filter_upwards [hvm, eventually_ge_atTop (1:ℕ),
    GoldbachGRHBudget.eventually_log_pow_le 2 (1/10) 1 (by norm_num) (by norm_num)] with Y hY hY1 hlog
  have hy : (1:ℝ)≤Y := by exact_mod_cast hY1
  have hy0 : 0<(Y:ℝ) := by linarith
  apply (primitiveMass_le_vm Y hY1 w hw).trans
  calc
    _ ≤ 2*(C*(Y:ℝ)^(1-δ)) + 16*((Y:ℝ)^(11/15:ℝ)*(Y:ℝ)^(1/10:ℝ)) := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤2)
        exact hY.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy (by linarith)) hC.le)
      · rw [← mul_assoc (16:ℝ)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [one_mul] using hlog
    _ ≤ 2*(C*(Y:ℝ)^(1-δ)) + 16*(Y:ℝ)^(1-δ) := by
      rw [← Real.rpow_add hy0]
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy (by linarith)) (by norm_num)
    _ = _ := by ring

/-- In the Montgomery family estimate the exponent is at most
eight thirds times the distance to one below the seven-eighths line. -/
theorem band_saving {X B σ : ℝ} (hx : 1≤X) (hB : 0≤B) (hcap : B≤X^(59/80:ℝ))
    (_hσ : 1/2≤σ) (hσ' : σ≤7/8) :
    X^(2*σ-1)*B^(3*(1-σ)/(2-σ)) ≤ X^(239/240:ℝ) := by
  have hx0 : 0<X := by linarith
  have ha : 0≤1-σ := by linarith
  have hb : 0<2-σ := by linarith
  have hpow : 0≤3*(1-σ)/(2-σ) := by positivity
  have hs : 3*(1-σ)/(2-σ) ≤ 8/3*(1-σ) := by
    apply (div_le_iff₀ hb).2
    have hm := mul_le_mul_of_nonneg_right (by linarith : 3 ≤ (8/3:ℝ)*(2-σ)) ha
    linarith only [hm]
  calc
    _ ≤ X^(2*σ-1)*(X^(59/80:ℝ))^(3*(1-σ)/(2-σ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hB hcap hpow) (by positivity)
    _ = X^((2*σ-1)+(59/80:ℝ)*(3*(1-σ)/(2-σ))) := by
      rw [← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hs,hσ'])

theorem height_budget :
    ∀ᶠ n : ℕ in atTop, ∀ R : ℝ, 0<R → R ≤ (n:ℝ)^(11/30:ℝ) →
      (2*R)^2*(2*(n:ℝ)^(1/480:ℝ)*(n:ℝ)^(11/30:ℝ)/R) ≤ (n:ℝ)^(59/80:ℝ) := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/480)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (8:ℝ)), eventually_ge_atTop (1:ℕ)] with n hn hn1
  intro R hR hRp
  change 8 ≤ (n:ℝ)^(1/480:ℝ) at hn
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn1
  calc
    _ = 8*R*(n:ℝ)^(1/480:ℝ)*(n:ℝ)^(11/30:ℝ) := by field_simp; ring
    _ ≤ (n:ℝ)^(1/480:ℝ)*(n:ℝ)^(11/30:ℝ)*(n:ℝ)^(1/480:ℝ)*(n:ℝ)^(11/30:ℝ) := by gcongr
    _ = _ := by rw [← Real.rpow_add hn0, ← Real.rpow_add hn0, ← Real.rpow_add hn0]; norm_num

/-- The weighted Montgomery count on the part of the strip ending at seven eighths.
No zero-free hypothesis occurs here. -/
theorem counted_band :
    ∃ C : ℝ, 0<C ∧ ∀ {X T σ : ℝ} {Q : ℕ},
      1≤X → 1≤Q → 2≤T → 1/2≤σ → σ≤7/8 → (Q:ℝ)^2*T ≤ X^(59/80:ℝ) →
      ∀ F : Finset OAI.Ostmann.PrimitiveComplexCharacter, (∀ χ ∈ F, χ.modulus≤Q) →
        X^(2*σ-1) * (∑ χ ∈ F, (((OAI.Ostmann.V1 χ).count σ T):ℝ)) ≤
          C*X^(239/240:ℝ)*(Real.log X)^13 := by
  obtain ⟨C,hC,hCount⟩ := OAI.Ostmann.V1f0
  refine ⟨C,hC,?_⟩
  intro X T σ Q hx hQ hT hs hs' hQT F hF
  have h1 : (1:ℝ)≤Q := by exact_mod_cast hQ
  have ht : 0<T := by linarith
  have hq : 0<(Q:ℝ) := by linarith
  have hlo : 1≤(Q:ℝ)*T := one_le_mul_of_one_le_of_one_le h1 (by linarith)
  have hscale : (Q:ℝ)*T ≤ X := calc
    _ ≤ (Q:ℝ)^2*T := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hq.le (sub_nonneg.mpr h1)]) ht.le
    _ ≤ X^(59/80:ℝ) := hQT
    _ ≤ X := by simpa only [Real.rpow_one] using
                  (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (59/80:ℝ)≤1))
  have hl := pow_le_pow_left₀ (Real.log_nonneg hlo)
    (Real.log_le_log (by linarith only [hlo]) hscale) 13
  have hc := hCount Q hQ T σ hT hs (by linarith) F hF
  have hb := band_saving hx (by positivity : 0≤(Q:ℝ)^2*T) hQT hs hs'
  calc
    _ ≤ X^(2*σ-1)*(C*((Q:ℝ)^2*T)^(3*(1-σ)/(2-σ))*(Real.log ((Q:ℝ)*T))^13) :=
      mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg (by linarith) _)
    _ = C*(X^(2*σ-1)*((Q:ℝ)^2*T)^(3*(1-σ)/(2-σ)))*(Real.log ((Q:ℝ)*T))^13 := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hb hC.le) hl
      (pow_nonneg (Real.log_nonneg hlo) _) (by positivity)

namespace Riesz

noncomputable def hinge (k : ℕ) (u : ℝ) : ℂ := (max (u-(k:ℝ)) 0 : ℝ)

theorem hinge_cont (k : ℕ) : Continuous (hinge k) := by unfold hinge; fun_prop

structure Test (Y : ℕ) where
  f : ℝ → ℂ
  df : ℝ → ℂ
  ddf : ℝ → ℂ
  first : ∀ u, HasDerivAt f (df u) u
  second : ∀ u, HasDerivAt df (ddf u) u
  smooth₂ : Continuous ddf
  right : f Y = 0
  right₁ : df Y = 0

theorem atom {Y k : ℕ} (F : Test Y) (hk : 1≤k) (hkY : k≤Y) :
    (∫ u in (1:ℝ)..(Y:ℝ), hinge k u * F.ddf u) = F.f k := by
  have h1 : (1:ℝ)≤k := by exact_mod_cast hk
  have h2 : (k:ℝ)≤Y := by exact_mod_cast hkY
  have hcont : Continuous (fun u => hinge k u * F.ddf u) := (hinge_cont k).mul F.smooth₂
  have hdf : Continuous F.df := continuous_iff_continuousAt.mpr fun u => (F.second u).continuousAt
  have hz : (∫ u in (1:ℝ)..(k:ℝ), hinge k u * F.ddf u) = 0 := by
    calc
      _ = ∫ u in (1:ℝ)..(k:ℝ), (0:ℂ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le h1] at hu
        simp [hinge, max_eq_right (sub_nonpos.mpr hu.2)]
      _ = _ := by simp
  have hr : (∫ u in (k:ℝ)..(Y:ℝ), hinge k u * F.ddf u) =
      ∫ u in (k:ℝ)..(Y:ℝ), ((u:ℂ)-(k:ℂ))*F.ddf u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le h2] at hu
    simp [hinge,max_eq_left (sub_nonneg.mpr hu.1)]
  have hd (u : ℝ) : HasDerivAt (fun t : ℝ => (t:ℂ)-(k:ℂ)) (1:ℂ) u := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x:=u)).sub_const (k:ℂ)
  have hfI : (∫ u in (k:ℝ)..(Y:ℝ), F.df u) = F.f Y - F.f k :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => F.first u) (hdf.intervalIntegrable _ _)
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=(k:ℝ)) (b:=(Y:ℝ)) (u':=fun _ => (1:ℂ)) (v':=F.ddf)
    (by fun_prop : Continuous (fun t : ℝ => (t:ℂ)-(k:ℂ))).continuousOn hdf.continuousOn
    (fun u _ => hd u) (fun u _ => F.second u) intervalIntegrable_const (F.smooth₂.intervalIntegrable _ _)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 1 k)
    (hcont.intervalIntegrable k Y), hz,zero_add,hr]
  simpa only [Complex.ofReal_natCast,F.right,F.right₁,sub_self,mul_zero,zero_mul,one_mul,hfI,zero_sub,neg_neg] using hparts

noncomputable def sumHinge (Y : ℕ) (a : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑ k ∈ range (Y+1), a k * hinge k u

theorem sumHinge_cont (Y : ℕ) (a : ℕ → ℂ) : Continuous (sumHinge Y a) :=
  continuous_finsetSum _ (fun k _ => continuous_const.mul (hinge_cont k))

theorem finite_test {Y : ℕ} (F : Test Y) (a : ℕ → ℂ) (hzero : a 0 = 0) :
    (∫ u in (1:ℝ)..(Y:ℝ), sumHinge Y a u * F.ddf u) = ∑ k ∈ range (Y+1), a k * F.f k := by
  unfold sumHinge
  simp only [Finset.sum_mul]
  have hi (k : ℕ) (_ : k ∈ range (Y+1)) :
      IntervalIntegrable (fun u => a k * hinge k u * F.ddf u) volume (1:ℝ) Y :=
    ((continuous_const.mul (hinge_cont k)).mul F.smooth₂).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hi]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hk0 : k=0
  · subst k; simp [hzero]
  · have he := atom (k:=k) F (by omega) (Nat.le_of_lt_succ (mem_range.mp hk))
    simp only [mul_assoc, intervalIntegral.integral_const_mul,he]

open OAI.Ostmann

theorem riesz_finite (Y : ℕ) {u : ℝ} (hu : 0<u) (hY : u≤Y) (a : ℕ → ℂ) :
    (u:ℂ) * (∑' k : ℕ, a k * V4t ((k:ℝ)/u)) = sumHinge Y a u := by
  rw [tsum_eq_sum (s:=range (Y+1))]
  · unfold sumHinge
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    have hsc : u * max (1-(k:ℝ)/u) 0 = max (u-(k:ℝ)) 0 := by
      rw [mul_max_of_nonneg _ _ hu.le, mul_zero, mul_sub,mul_one]
      congr 2; field_simp
    calc
      _ = a k * ((u * max (1-(k:ℝ)/u) 0:ℝ):ℂ) := by unfold V4t; push_cast; ring
      _ = _ := by rw [hsc]; rfl
  · intro k hk
    have hk' : Y < k := by simpa using hk
    have hku : 1≤(k:ℝ)/u := (one_le_div hu).2 (hY.trans (by exact_mod_cast hk'.le))
    simp [V4t,max_eq_right (sub_nonpos.mpr hku)]

theorem character_test {Y : ℕ} (hY : 1≤Y) (F : Test Y) (χ : PrimitiveComplexCharacter) :
    (∑ k ∈ range (Y+1), Vl χ k * F.f k) =
      ∫ u in (1:ℝ)..(Y:ℝ), ((u:ℂ)*V81 χ u)*F.ddf u := by
  rw [← finite_test F (Vl χ) (by simp [Vl])]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le (by exact_mod_cast hY : (1:ℝ)≤Y)] at hu
  exact congrArg (· * F.ddf u) (riesz_finite Y (by linarith [hu.1]) hu.2 (Vl χ)).symm

theorem zeta_test {Y : ℕ} (hY : 1≤Y) (F : Test Y) :
    (∑ k ∈ range (Y+1), (ArithmeticFunction.vonMangoldt k:ℂ)*F.f k) =
      ∫ u in (1:ℝ)..(Y:ℝ), ((u:ℂ)*V6o u)*F.ddf u := by
  rw [← finite_test F (fun k => (ArithmeticFunction.vonMangoldt k:ℂ)) (by simp)]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le (by exact_mod_cast hY : (1:ℝ)≤Y)] at hu
  exact congrArg (· * F.ddf u) (riesz_finite Y (by linarith [hu.1]) hu.2 V1n).symm

/-- A twice differentiable kernel on the positive real axis. The finite zero
sum is differentiated before integrating, never by interchanging an infinite sum. -/
structure Kernel where
  g : ℝ → ℂ
  dg : ℝ → ℂ
  ddg : ℝ → ℂ
  first : ∀ x, 0<x → HasDerivAt g (dg x) x
  second : ∀ x, 0<x → HasDerivAt dg (ddg x) x
  c₂ : ∀ x, 0<x → ContinuousAt ddg x

noncomputable def Kernel.add (K L : Kernel) : Kernel where
  g x := K.g x + L.g x
  dg x := K.dg x + L.dg x
  ddg x := K.ddg x + L.ddg x
  first x hx := (K.first x hx).add (L.first x hx)
  second x hx := (K.second x hx).add (L.second x hx)
  c₂ x hx := (K.c₂ x hx).add (L.c₂ x hx)

noncomputable def Kernel.scale (z : ℂ) (K : Kernel) : Kernel where
  g x := z * K.g x
  dg x := z * K.dg x
  ddg x := z * K.ddg x
  first x hx := (K.first x hx).const_mul z
  second x hx := (K.second x hx).const_mul z
  c₂ x hx := continuousAt_const.mul (K.c₂ x hx)

noncomputable def Kernel.total {ι : Type*} (s : Finset ι) (K : ι → Kernel) : Kernel where
  g x := ∑ i ∈ s,(K i).g x
  dg x := ∑ i ∈ s,(K i).dg x
  ddg x := ∑ i ∈ s,(K i).ddg x
  first x hx := HasDerivAt.fun_sum fun i _ => (K i).first x hx
  second x hx := HasDerivAt.fun_sum fun i _ => (K i).second x hx
  c₂ x hx := tendsto_finsetSum s fun i _ => (K i).c₂ x hx

noncomputable def linear : Kernel where
  g x := (x:ℂ)
  dg _ := 1
  ddg _ := 0
  first x _ := by simpa using (hasDerivAt_id x).ofReal_comp
  second x _ := hasDerivAt_const x _
  c₂ _ _ := continuousAt_const

noncomputable def pole : Kernel where
  g x := (x:ℂ)^2/2
  dg x := (x:ℂ)
  ddg _ := 1
  first x _ := by
    convert ((Complex.ofRealCLM.hasDerivAt (x:=x)).pow 2).div_const 2 using 1 <;> simp
  second x _ := linear.first x (by assumption)
  c₂ _ _ := continuousAt_const

noncomputable def orderTerm : Kernel where
  g := V86.V6j
  dg x := (Real.log x:ℂ)
  ddg x := (x:ℂ)⁻¹
  first x hx := by
    have h := (linear.first x hx).mul
      (((Real.hasDerivAt_log hx.ne').ofReal_comp).sub_const (1:ℂ))
    change HasDerivAt (fun y : ℝ => (y:ℂ)*((Real.log y:ℂ)-1)) (Real.log x:ℂ) x
    simpa [linear,show (x:ℂ)≠0 by exact_mod_cast hx.ne'] using! h
  second x hx := by simpa using (Real.hasDerivAt_log hx.ne').ofReal_comp
  c₂ x hx := Complex.continuous_ofReal.continuousAt.inv₀ (by exact_mod_cast hx.ne')

noncomputable def zeroTerm (ρ : ℂ) (hρ : 0<ρ.re) : Kernel where
  g x := V82.Vbb x ρ
  dg x := (x:ℂ)^ρ/ρ
  ddg x := (x:ℂ)^(ρ-1)
  first x hx := by
    have hn : ρ ≠ -1 := by rintro rfl; norm_num at hρ
    apply ((hasDerivAt_ofReal_cpow_const' hx.ne' hn).div_const ρ).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [V82.V1h6 y hy,mul_comm ρ (ρ+1),← div_div]
  second x hx := by
    have hn : ρ≠0 := by rintro rfl; simp at hρ
    simpa [hn] using ((hasDerivAt_ofReal_cpow_const hx.ne' hn).div_const ρ)
  c₂ x hx := Complex.continuousAt_ofReal_cpow_const x _ (Or.inr hx.ne')

theorem positive_on_interval {Y : ℕ} (hY : 1≤Y) {x : ℝ} (hx : x ∈ [[(1:ℝ),(Y:ℝ)]]) : 0<x := by
  rw [Set.uIcc_of_le (by exact_mod_cast hY : (1:ℝ)≤Y)] at hx
  exact lt_of_lt_of_le zero_lt_one hx.1

theorem transfer {Y : ℕ} (hY : 1≤Y) (F : Test Y) (hL : F.f 1=0) (hL' : F.df 1=0)
    (K : Kernel) :
    (∫ u in (1:ℝ)..(Y:ℝ), K.g u * F.ddf u) = ∫ u in (1:ℝ)..(Y:ℝ), K.ddg u * F.f u := by
  have hfirst (x : ℝ) (hx : x ∈ [[(1:ℝ),(Y:ℝ)]]) := K.first x (positive_on_interval hY hx)
  have hsecond (x : ℝ) (hx : x ∈ [[(1:ℝ),(Y:ℝ)]]) := K.second x (positive_on_interval hY hx)
  have hg : ContinuousOn K.g [[(1:ℝ),(Y:ℝ)]] := fun x hx => (hfirst x hx).continuousAt.continuousWithinAt
  have hdg : ContinuousOn K.dg [[(1:ℝ),(Y:ℝ)]] := fun x hx => (hsecond x hx).continuousAt.continuousWithinAt
  have hddg : ContinuousOn K.ddg [[(1:ℝ),(Y:ℝ)]] := fun x hx =>
    (K.c₂ x (positive_on_interval hY hx)).continuousWithinAt
  have hf : Continuous F.f := continuous_iff_continuousAt.mpr fun x => (F.first x).continuousAt
  have hdf : Continuous F.df := continuous_iff_continuousAt.mpr fun x => (F.second x).continuousAt
  have h₁ := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hg hdf.continuousOn
    (fun x hx => hfirst x (Set.mem_Icc_of_Ioo hx)) (fun x _ => F.second x)
    hdg.intervalIntegrable (F.smooth₂.intervalIntegrable _ _)
  have h₂ := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hdg hf.continuousOn
    (fun x hx => hsecond x (Set.mem_Icc_of_Ioo hx)) (fun x _ => F.first x)
    hddg.intervalIntegrable (hdf.intervalIntegrable _ _)
  rw [h₁,h₂,F.right,F.right₁,hL,hL']; ring

theorem test_error {Y : ℕ} (hY : 1≤Y) (F : Test Y) (hL : F.f 1=0) (hL' : F.df 1=0)
    (K : Kernel) (a : ℕ → ℂ) (ha : a 0=0) {B D : ℝ}
    (hb : ∀ x ∈ Set.Icc (1:ℝ) (Y:ℝ), ‖sumHinge Y a x+K.g x‖≤B)
    (hd : ∀ x ∈ Set.Icc (1:ℝ) (Y:ℝ), ‖F.ddf x‖≤D) :
    ‖(∑ k ∈ range (Y+1), a k * F.f k) + ∫ x in (1:ℝ)..(Y:ℝ), K.ddg x * F.f x‖ ≤
      B*D*((Y:ℝ)-1) := by
  have hle : (1:ℝ) ≤ Y := by exact_mod_cast hY
  have hK : ContinuousOn K.g [[(1:ℝ),(Y:ℝ)]] := fun x hx =>
    (K.first x (positive_on_interval hY hx)).continuousAt.continuousWithinAt
  have hi₁ : IntervalIntegrable (fun x => sumHinge Y a x * F.ddf x) volume (1:ℝ) Y :=
    ((sumHinge_cont Y a).mul F.smooth₂).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun x => K.g x * F.ddf x) volume (1:ℝ) Y :=
    (hK.mul F.smooth₂.continuousOn).intervalIntegrable
  rw [← finite_test F a ha,← transfer hY F hL hL' K,← intervalIntegral.integral_add hi₁ hi₂]
  simp_rw [← add_mul]
  have hr := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(1:ℝ)) (b:=(Y:ℝ))
    (f:=fun x => (sumHinge Y a x+K.g x)*F.ddf x) (C:=B*D) (fun x hx => by
      rw [Set.uIoc_of_le hle] at hx
      rw [norm_mul]
      exact mul_le_mul (hb x ⟨hx.1.le,hx.2⟩) (hd x ⟨hx.1.le,hx.2⟩) (norm_nonneg _)
        ((norm_nonneg _).trans (hb x ⟨hx.1.le,hx.2⟩)))
  simpa only [abs_of_nonneg (sub_nonneg.mpr hle)] using hr

/-- The imported Riesz error and the high-zero tail, after testing against a
compact window.  The constant is independent of the character and height. -/
theorem character_formula :
    ∃ E : ℝ, 0<E ∧ ∀ {Y : ℕ} (_ : 1≤Y) (F : Test Y),
      F.f 1=0 → F.df 1=0 → ∀ {D U : ℝ}, (∀ x ∈ Set.Icc (1:ℝ) (Y:ℝ), ‖F.ddf x‖≤D) →
      2≤U → ∀ χ : PrimitiveComplexCharacter,
      ‖(∑ k ∈ range (Y+1), Vl χ k * F.f k) +
        ∫ x in (1:ℝ)..(Y:ℝ),
          ((∑ i ∈ (V1 χ).V14 U, (x:ℂ)^((V1 χ).zeros i-1)) +
           (analyticOrderNatAt χ.L 0:ℂ) * (x:ℂ)⁻¹) * F.f x‖ ≤
        (E*Real.sqrt Y*(1+Real.log χ.modulus) +
          (1024/Real.log (14/13))*(Y:ℝ)^2*Real.log ((χ.modulus:ℝ)*(U+2))/U) * D * ((Y:ℝ)-1) := by
  obtain ⟨E,hE,H⟩ := V86.Vt5
  refine ⟨E,hE,?_⟩
  intro Y hY F hL hL' D U hd hU χ
  obtain ⟨c,hc⟩ := H χ
  let S := Kernel.total ((V1 χ).V14 U) (fun i => zeroTerm ((V1 χ).zeros i) ((V1 χ).in_strip i).1)
  let K := (S.add (orderTerm.scale (analyticOrderNatAt χ.L 0:ℂ))).add (linear.scale c)
  have hq : 1≤(χ.modulus:ℝ) := by exact_mod_cast χ.positive
  have hl : 0≤Real.log ((χ.modulus:ℝ)*(U+2)) := Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le hq (by linarith))
  have hK (x : ℝ) (hx : x ∈ Set.Icc (1:ℝ) (Y:ℝ)) :
      sumHinge Y (Vl χ) x+K.g x = V86.V7p χ c x - Vex.V56 χ x U := by
    rw [← riesz_finite Y (lt_of_lt_of_le zero_lt_one hx.1) hx.2, Vex.V19t, V86.V7p]
    change (x:ℂ)*V81 χ x+((∑ i ∈ (V1 χ).V14 U,V82.Vbb x ((V1 χ).zeros i))+
      (analyticOrderNatAt χ.L 0:ℂ)*V86.V6j x+c*(x:ℂ))=_
    unfold V86.V6j; ring
  have hb (x : ℝ) (hx : x ∈ Set.Icc (1:ℝ) (Y:ℝ)) := calc
    ‖sumHinge Y (Vl χ) x+K.g x‖ ≤ ‖V86.V7p χ c x‖+‖Vex.V56 χ x U‖ := hK x hx ▸ norm_sub_le _ _
    _ ≤ E*Real.sqrt x*(1+Real.log χ.modulus)+
        (1024/Real.log (14/13))*x^2*Real.log ((χ.modulus:ℝ)*(U+2))/U :=
          add_le_add (hc x hx.1) (Vex.Vwi _ χ.positive x U hx.1 hU χ le_rfl)
    _ ≤ E*Real.sqrt Y*(1+Real.log χ.modulus)+
        (1024/Real.log (14/13))*(Y:ℝ)^2*Real.log ((χ.modulus:ℝ)*(U+2))/U := by
          have hx' : 0≤x := by linarith [hx.1]
          have hLq : 0≤Real.log (χ.modulus:ℝ) := Real.log_nonneg hq
          gcongr <;> exact hx.2
  simpa only [K,S,Kernel.add,Kernel.scale,Kernel.total,zeroTerm,orderTerm,linear,mul_zero,add_zero] using
    test_error hY F hL hL' K (Vl χ) (by simp [Vl]) hb hd

/-- The pole has second derivative one, so the principal expansion retains
the continuous main integral instead of dropping it as an error. -/
theorem zeta_formula :
    ∃ E : ℝ, 0<E ∧ ∀ {Y : ℕ} (_ : 1≤Y) (F : Test Y),
      F.f 1=0 → F.df 1=0 → ∀ {D U : ℝ}, (∀ x ∈ Set.Icc (1:ℝ) (Y:ℝ), ‖F.ddf x‖≤D) →
      2≤U →
      ‖(∑ k ∈ range (Y+1), V1n k * F.f k) +
        ∫ x in (1:ℝ)..(Y:ℝ),
          ((∑ j ∈ Vx.V3b U, (x:ℂ)^(j.val.1-1)) - 1) * F.f x‖ ≤
        (E*Real.sqrt Y + (2496/Real.log (14/13))*(Y:ℝ)^2*Real.log (U+2)/U) * D * ((Y:ℝ)-1) := by
  obtain ⟨E,hE,H⟩ := V86.Vt3
  refine ⟨E,hE,?_⟩
  intro Y hY F hL hL' D U hd hU
  let S := Kernel.total (Vx.V3b U) (fun j => zeroTerm j.val.1 j.property.1.1)
  let K := (S.add (pole.scale (-1))).add (linear.scale (logDeriv riemannZeta 0))
  have hK (x : ℝ) (hx : x ∈ Set.Icc (1:ℝ) (Y:ℝ)) :
      sumHinge Y V1n x+K.g x = V86.V7n x - Vex.V67 x U := by
    rw [← riesz_finite Y (lt_of_lt_of_le zero_lt_one hx.1) hx.2, Vex.V1hw, V86.V7n]
    change (x:ℂ)*V6o x+((∑ j ∈ Vx.V3b U,V82.Vbb x j.val.1) +
      (-1)*((x:ℂ)^2/2)+(logDeriv riemannZeta 0)*(x:ℂ))=_
    ring
  have hb (x : ℝ) (hx : x ∈ Set.Icc (1:ℝ) (Y:ℝ)) := calc
    ‖sumHinge Y V1n x+K.g x‖ ≤ ‖V86.V7n x‖+‖Vex.V67 x U‖ := hK x hx ▸ norm_sub_le _ _
    _ ≤ E*Real.sqrt x + (2496/Real.log (14/13))*x^2*Real.log (U+2)/U :=
          add_le_add (H x hx.1) (Vex.V13t x U hx.1 hU)
    _ ≤ E*Real.sqrt Y + (2496/Real.log (14/13))*(Y:ℝ)^2*Real.log (U+2)/U := by
          have hx' : 0≤x := by linarith [hx.1]
          have hl : 0≤Real.log (U+2) := Real.log_nonneg (by linarith)
          gcongr <;> exact hx.2
  simpa only [K,S,Kernel.add,Kernel.scale,Kernel.total,zeroTerm,pole,linear,mul_zero,mul_one,add_zero,
    sub_eq_add_neg] using test_error hY F hL hL' K V1n (by simp [V1n]) hb hd

noncomputable def bump : ContDiffBump (3/8:ℝ) := ⟨1/8,3/16,by norm_num,by norm_num⟩
noncomputable def weight (x : ℝ) : ℂ := (bump x:ℝ)

theorem weight_le (x : ℝ) : ‖weight x‖≤1 := by
  simpa only [weight,Complex.norm_real,Real.norm_of_nonneg bump.nonneg] using (bump.le_one (x:=x))

theorem weight_flat (x : ℝ) (hx : x ∈ Set.Icc (1/4:ℝ) (1/2)) : weight x=1 := by
  unfold weight
  rw [bump.one_of_mem_closedBall,Complex.ofReal_one]
  rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
  change -(1/8:ℝ)≤x-3/8 ∧ x-3/8≤1/8
  constructor <;> linarith [hx.1,hx.2]

theorem bump_off {x : ℝ} (h : x<3/16 ∨ 9/16<x) :
    bump x=0 ∧ deriv bump x=0 := by
  have hd : bump.rOut < dist x (3/8:ℝ) := by
    change 3/16 < |x-3/8|
    rcases h with h|h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  refine ⟨bump.zero_of_le_dist hd.le,deriv_of_notMem_tsupport ?_⟩
  rw [bump.tsupport_eq,Metric.mem_closedBall]; exact not_le.mpr hd

theorem bump_out {x : ℝ} (h : x<1/8 ∨ 5/8<x) :
    bump x=0 ∧ deriv bump x=0 :=
  bump_off (h.imp (fun h => by linarith) (fun h => by linarith))

theorem weight_one : weight 1=0 := by simp [weight,(bump_out (x:=1) (Or.inr (by norm_num))).1]

noncomputable def frequency (v : ℝ) : ℂ := ((2*Real.pi*v:ℝ):ℂ)*Complex.I
noncomputable def wave (v u : ℝ) : ℂ := Complex.exp ((u:ℂ)*frequency v)

theorem wave_phase (v u : ℝ) : wave v u=phase (u*v) := by
  unfold wave frequency phase
  push_cast
  congr 1; ring

theorem norm_wave (v u : ℝ) : ‖wave v u‖=1 := by
  rw [wave_phase]; exact Complex.norm_exp_ofReal_mul_I _

theorem norm_frequency (v : ℝ) : ‖frequency v‖=2*Real.pi*|v| := by
  simp [frequency,abs_of_pos Real.pi_pos]

theorem wave_deriv (v u : ℝ) : HasDerivAt (wave v) (wave v u*frequency v) u := by
  have hc : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 u := by simpa using (hasDerivAt_id u).ofReal_comp
  change HasDerivAt (fun t : ℝ => Complex.exp ((t:ℂ)*frequency v)) _ u
  simpa only [wave,one_mul] using! (hc.mul_const (frequency v)).cexp

noncomputable def amp (Y : ℕ) (u : ℝ) : ℂ := weight (u/Y)
noncomputable def amp₁ (Y : ℕ) (u : ℝ) : ℂ := (deriv bump (u/Y)/Y : ℝ)
noncomputable def amp₂ (Y : ℕ) (u : ℝ) : ℂ := (deriv (deriv bump) (u/Y)/(Y:ℝ)^2 : ℝ)

theorem amp_deriv (Y : ℕ) (u : ℝ) : HasDerivAt (amp Y) (amp₁ Y u) u := by
  have hb : Differentiable ℝ bump := (bump.contDiff (n:=1)).differentiable (by norm_num)
  have hh := (hb (u/Y)).hasDerivAt.comp u ((hasDerivAt_id u).div_const (Y:ℝ))
  change HasDerivAt (fun y : ℝ => ((bump (y/Y):ℝ):ℂ)) _ u
  simpa [amp₁,div_eq_mul_inv] using! hh.ofReal_comp

theorem amp₁_deriv (Y : ℕ) (u : ℝ) : HasDerivAt (amp₁ Y) (amp₂ Y u) u := by
  have hb : Differentiable ℝ (deriv bump) := (bump.contDiff (n:=2)).differentiable_deriv_two
  have hh := (((hb (u/Y)).hasDerivAt.comp u ((hasDerivAt_id u).div_const (Y:ℝ))).div_const (Y:ℝ)).ofReal_comp
  change HasDerivAt (fun y : ℝ => ((deriv bump (y/Y)/Y:ℝ):ℂ)) _ u
  simpa [amp₂,div_eq_mul_inv,pow_two,mul_assoc] using! hh

theorem amp₂_cont (Y : ℕ) : Continuous (amp₂ Y) := by
  have hb : Continuous (deriv (deriv bump)) := ((bump.contDiff (n:=3)).deriv' (n:=2)).continuous_deriv (by norm_num)
  exact Complex.continuous_ofReal.comp ((hb.comp (continuous_id.div_const (Y:ℝ))).div_const _)

noncomputable def packet (Y : ℕ) (v : ℝ) : Test Y where
  f u := amp Y u*wave v u
  df u := (amp₁ Y u+amp Y u*frequency v)*wave v u
  ddf u := (amp₂ Y u+2*amp₁ Y u*frequency v+amp Y u*(frequency v)^2)*wave v u
  first u := by
    convert (amp_deriv Y u).mul (wave_deriv v u) using 1; ring
  second u := by
    convert ((amp₁_deriv Y u).add ((amp_deriv Y u).mul_const (frequency v))).mul (wave_deriv v u) using 1
    simp only [Pi.add_apply]; ring
  smooth₂ := by
    have h0 : Continuous (amp Y) := continuous_iff_continuousAt.mpr fun u => (amp_deriv Y u).continuousAt
    have h1 : Continuous (amp₁ Y) := continuous_iff_continuousAt.mpr fun u => (amp₁_deriv Y u).continuousAt
    have he : Continuous (wave v) := continuous_iff_continuousAt.mpr fun u => (wave_deriv v u).continuousAt
    exact (((amp₂_cont Y).add ((continuous_const.mul h1).mul continuous_const)).add
      (h0.mul continuous_const)).mul he
  right := by
    by_cases h : Y=0
    · subst Y; simp [amp,weight,(bump_out (x:=0) (Or.inl (by norm_num))).1]
    · simp [amp,weight,div_self (by exact_mod_cast h : (Y:ℝ)≠0),(bump_out (x:=1) (Or.inr (by norm_num))).1]
  right₁ := by
    by_cases h : Y=0
    · subst Y; simp [amp,amp₁,weight,(bump_out (x:=0) (Or.inl (by norm_num))).1]
    · have hh := bump_out (x:=1) (Or.inr (by norm_num))
      simp [amp,amp₁,weight,div_self (by exact_mod_cast h : (Y:ℝ)≠0),hh.1,hh.2]

theorem packet_left {Y : ℕ} (hY : 16≤Y) (v : ℝ) :
    (packet Y v).f 1=0 ∧ (packet Y v).df 1=0 := by
  have hr : 16≤(Y:ℝ) := by exact_mod_cast hY
  have h : 1/(Y:ℝ)<1/8 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  obtain ⟨h₀,h₁⟩ := bump_out (Or.inl h)
  rw [one_div] at h₀ h₁
  simp [packet,amp,amp₁,weight,h₀,h₁]

set_option maxHeartbeats 600000 in
/-- The same bump and the same constant work at every scale and frequency. -/
theorem packet_bound : ∃ M : ℝ, 1≤M ∧ ∀ {Y : ℕ}, 1≤Y → ∀ v u : ℝ,
    ‖(packet Y v).ddf u‖ ≤ M*((Y:ℝ)⁻¹ + 2*Real.pi*|v|)^2 := by
  have hc₁ : Continuous (deriv bump) := (bump.contDiff (n:=1)).continuous_deriv (by norm_num)
  have hc₂ : Continuous (deriv (deriv bump)) := ((bump.contDiff (n:=3)).deriv' (n:=2)).continuous_deriv (by norm_num)
  obtain ⟨A,hA⟩ := bump.hasCompactSupport.deriv.exists_bound_of_continuous hc₁
  obtain ⟨B,hB⟩ := bump.hasCompactSupport.deriv.deriv.exists_bound_of_continuous hc₂
  let M := max 1 (max A B)
  have hm : 1≤M := le_max_left _ _
  refine ⟨M,hm,?_⟩
  intro Y hY v u
  have hy : 0<(Y:ℝ) := by exact_mod_cast hY
  have hM₀ : ‖amp Y u‖≤M := (weight_le _).trans hm
  have hM₁ : ‖amp₁ Y u‖ ≤ M*(Y:ℝ)⁻¹ := by
    rw [amp₁,Complex.norm_real,norm_div,Real.norm_of_nonneg hy.le,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((hA _).trans ((le_max_left _ _).trans (le_max_right _ _))) (by positivity)
  have hM₂ : ‖amp₂ Y u‖ ≤ M*((Y:ℝ)⁻¹)^2 := by
    rw [amp₂,Complex.norm_real,norm_div,Real.norm_of_nonneg (sq_nonneg _),div_eq_mul_inv,inv_pow]
    exact mul_le_mul_of_nonneg_right ((hB _).trans ((le_max_right _ _).trans (le_max_right _ _))) (by positivity)
  change ‖(amp₂ Y u+2*amp₁ Y u*frequency v+amp Y u*(frequency v)^2)*wave v u‖≤_
  rw [norm_mul,norm_wave,mul_one]
  calc
    _ ≤ (‖amp₂ Y u‖+‖2*amp₁ Y u*frequency v‖)+‖amp Y u*(frequency v)^2‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ M*((Y:ℝ)⁻¹)^2+2*(M*(Y:ℝ)⁻¹)*(2*Real.pi*|v|)+M*(2*Real.pi*|v|)^2 := by
      simp only [norm_mul,Complex.norm_two,norm_pow,norm_frequency]
      exact add_le_add (add_le_add hM₂ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM₁ (by norm_num)) (by positivity)))
        (mul_le_mul_of_nonneg_right hM₀ (sq_nonneg _))
    _ = _ := by ring

theorem packet_val (Y : ℕ) (v u : ℝ) :
    (packet Y v).f u = weight (u/Y)*phase (u*v) := by
  change amp Y u*wave v u=_
  rw [wave_phase]; rfl

theorem packet_norm (Y : ℕ) (v u : ℝ) : ‖(packet Y v).f u‖≤1 := by
  change ‖amp Y u*wave v u‖≤1
  rw [norm_mul,norm_wave,mul_one]; exact weight_le _

theorem packet_at_zero (Y : ℕ) (v : ℝ) : (packet Y v).f 0=0 := by
  simp [packet_val,weight,(bump_out (x:=0) (Or.inl (by norm_num))).1]

/-- Twice integrating the discrepancy of unit lattice weights leaves a bounded
quadratic in the fractional part.  This controls the discrete principal model. -/
noncomputable def unitCoeff (k : ℕ) : ℂ := if k=0 then 0 else 1

theorem lattice_partial (m : ℕ) (x : ℝ) (h : (m:ℝ)≤x) :
    sumHinge m unitCoeff x = (m:ℂ)*(x:ℂ) - (m:ℂ)*((m:ℂ)+1)/2 := by
  induction m with
  | zero => simp [sumHinge,unitCoeff]
  | succ m ih =>
    have hm : (m:ℝ)+1≤x := by simpa using h
    have he := ih (by linarith : (m:ℝ)≤x)
    unfold sumHinge at he ⊢
    rw [sum_range_succ,he]
    simp only [unitCoeff,Nat.succ_ne_zero,ite_false,one_mul,hinge,Nat.cast_succ,
      max_eq_left (sub_nonneg.mpr hm),Complex.ofReal_sub,Complex.ofReal_add,
      Complex.ofReal_natCast,Complex.ofReal_one]
    ring

theorem lattice_hinge (Y : ℕ) (x : ℝ) (h₀ : 0≤x) (hY : x≤Y) :
    sumHinge Y unitCoeff x = (⌊x⌋₊:ℂ)*(x:ℂ) - (⌊x⌋₊:ℂ)*((⌊x⌋₊:ℂ)+1)/2 := by
  rw [← lattice_partial ⌊x⌋₊ x (Nat.floor_le h₀)]
  unfold sumHinge
  apply Eq.symm
  apply sum_subset (range_mono (Nat.succ_le_succ (Nat.floor_le_of_le hY)))
  intro k _ hk
  have hfk : ⌊x⌋₊<k := by simpa using hk
  have hxk : x<(k:ℝ) := (Nat.floor_lt h₀).mp hfk
  simp [hinge,max_eq_right (sub_nonpos.mpr hxk.le)]

theorem discrete_pole {Y : ℕ} (hY : 1≤Y) (F : Test Y) (h₀ : F.f 0=0)
    (hL : F.f 1=0) (hL' : F.df 1=0) {D : ℝ}
    (hd : ∀ x ∈ Set.Icc (1:ℝ) (Y:ℝ), ‖F.ddf x‖≤D) :
    ‖(∑ k ∈ range (Y+1), F.f k) - ∫ x in (1:ℝ)..(Y:ℝ), F.f x‖ ≤ (1/8)*D*((Y:ℝ)-1) := by
  let K := (pole.scale (-1)).add (linear.scale (1/2))
  have hb (x : ℝ) (hx : x ∈ Set.Icc (1:ℝ) (Y:ℝ)) : ‖sumHinge Y unitCoeff x+K.g x‖≤1/8 := by
    let d : ℝ := x-⌊x⌋₊
    have hx₀ : 0≤x := by linarith [hx.1]
    have h₁ : 0≤d := sub_nonneg.mpr (Nat.floor_le hx₀)
    have h₂ : d≤1 := by dsimp [d]; linarith [Nat.lt_floor_add_one x]
    have he : sumHinge Y unitCoeff x+K.g x = ((d*(1-d)/2:ℝ):ℂ) := by
      rw [lattice_hinge Y x hx₀ hx.2]
      dsimp [K,pole,linear,Kernel.add,Kernel.scale,d]
      push_cast; ring
    rw [he,Complex.norm_real,Real.norm_of_nonneg (by nlinarith [mul_nonneg h₁ (sub_nonneg.mpr h₂)])]
    nlinarith [sq_nonneg (d-1/2)]
  have h := test_error hY F hL hL' K unitCoeff (by simp [unitCoeff]) hb hd
  have hn (k : ℕ) : unitCoeff k * F.f k = F.f k := by
    by_cases hk : k=0 <;> simp [unitCoeff,hk,h₀]
  simpa only [K,Kernel.scale,Kernel.add,linear,pole,mul_one,mul_zero,add_zero,neg_one_mul,
    intervalIntegral.integral_neg,hn,sub_eq_add_neg] using h

noncomputable def mellinSum {ι : Type*} (s : Finset ι) (ρ : ι → ℂ) (Y : ℕ) (v : ℝ) : ℂ :=
  ∫ x in (1:ℝ)..(Y:ℝ), (∑ i ∈ s, (x:ℂ)^(ρ i-1)) * (packet Y v).f x

theorem mellin_integrable {ι : Type*} (s : Finset ι) (ρ : ι → ℂ) {Y : ℕ} (hY : 1≤Y) (F : Test Y) :
    IntervalIntegrable (fun x => (∑ i ∈ s, (x:ℂ)^(ρ i-1))*F.f x) volume (1:ℝ) Y := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  have hp := positive_on_interval hY hx
  have hu : ContinuousAt (fun t : ℝ => ∑ i ∈ s,(t:ℂ)^(ρ i-1)) x :=
    tendsto_finsetSum s (fun i _ => Complex.continuousAt_ofReal_cpow_const x (ρ i-1) (Or.inr hp.ne'))
  exact (hu.mul (F.first x).continuousAt).continuousWithinAt

theorem order_integral {Y : ℕ} (hY : 1≤Y) (v : ℝ) (a : ℂ) (ha : ‖a‖≤1) :
    ‖∫ x in (1:ℝ)..(Y:ℝ), (a*(x:ℂ)⁻¹)*(packet Y v).f x‖ ≤ 8 := by
  have hy : (1:ℝ)≤Y := by exact_mod_cast hY
  have hy' : 0<(Y:ℝ) := by linarith
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(1:ℝ)) (b:=(Y:ℝ))
    (f:=fun x => (a*(x:ℂ)⁻¹)*(packet Y v).f x) (C:=8/(Y:ℝ)) (fun x hx => by
      rw [Set.uIoc_of_le hy] at hx
      have xp : 0<x := by linarith [hx.1]
      by_cases h : x/Y<1/8
      · rw [packet_val,weight,(bump_out (Or.inl h)).1]; simp; positivity
      · have hinv : x⁻¹≤8/(Y:ℝ) := by
          rw [inv_eq_one_div,div_le_div_iff₀ xp hy']
          have := (le_div_iff₀ hy').mp (le_of_not_gt h)
          linarith
        rw [norm_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg xp.le]
        exact (mul_le_mul (mul_le_mul_of_nonneg_right ha (by positivity)) (packet_norm Y v x)
          (norm_nonneg _) (by positivity)).trans (by simpa using hinv))
  rw [abs_of_nonneg (sub_nonneg.mpr hy)] at hh
  exact hh.trans (calc
    _ ≤ 8/(Y:ℝ)*(Y:ℝ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 8 := div_mul_cancel₀ _ hy'.ne')

theorem nonprincipal_sample (Y : ℕ) (v : ℝ) (χ : PrimitiveComplexCharacter) :
    vmTwist Y (fun k => weight ((k:ℝ)/Y)) v χ.character =
      ∑ k ∈ range (Y+1), Vl χ k*(packet Y v).f k := by
  unfold vmTwist
  apply sum_congr rfl
  intro k _
  rw [packet_val,principal,ite_eq_right χ.nontrivial,sub_zero,Vl]
  ring

theorem principal_sample (Y : ℕ) (v : ℝ) :
    vmTwist Y (fun k => weight ((k:ℝ)/Y)) v (1 : DirichletCharacter ℂ 1) =
      (∑ k ∈ range (Y+1), V1n k*(packet Y v).f k) - ∑ k ∈ range (Y+1), (packet Y v).f k := by
  unfold vmTwist
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rw [Subsingleton.elim (k:ZMod 1) 1,map_one,packet_val,principal,ite_eq_left rfl,V1n]
  ring

theorem character_mellin :
    ∃ E M : ℝ, 0<E ∧ 1≤M ∧ ∀ {Y : ℕ}, 16≤Y → ∀ v U : ℝ, 2≤U →
      ∀ χ : PrimitiveComplexCharacter,
      ‖vmTwist Y (fun k => weight ((k:ℝ)/Y)) v χ.character +
        mellinSum ((V1 χ).V14 U) (V1 χ).zeros Y v‖ ≤
      (E*Real.sqrt Y*(1+Real.log χ.modulus) +
        (1024/Real.log (14/13))*(Y:ℝ)^2*Real.log ((χ.modulus:ℝ)*(U+2))/U) *
        (M*((Y:ℝ)⁻¹+2*Real.pi*|v|)^2) * ((Y:ℝ)-1) + 8 := by
  obtain ⟨E,hE,H⟩ := character_formula
  obtain ⟨M,hM,hD⟩ := packet_bound
  refine ⟨E,M,hE,hM,?_⟩
  intro Y hY v U hU χ
  have hY₁ : 1≤Y := by omega
  let F := packet Y v
  let a : ℂ := analyticOrderNatAt χ.L 0
  obtain ⟨hL,hL'⟩ := packet_left hY v
  have h := H hY₁ F hL hL' (fun x _ => hD hY₁ v x) hU χ
  have hi : IntervalIntegrable (fun x : ℝ => (a*(x:ℂ)⁻¹)*F.f x) volume (1:ℝ) Y := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    exact ((continuousAt_const.mul (orderTerm.c₂ x (positive_on_interval hY₁ hx))).mul
      (F.first x).continuousAt).continuousWithinAt
  simp_rw [add_mul] at h
  rw [intervalIntegral.integral_add (mellin_integrable _ _ hY₁ F) hi] at h
  rw [nonprincipal_sample]
  let A := ∑ k ∈ range (Y+1),Vl χ k*F.f k
  let B := mellinSum ((V1 χ).V14 U) (V1 χ).zeros Y v
  let R := ∫ x in (1:ℝ)..(Y:ℝ),(a*(x:ℂ)⁻¹)*F.f x
  change ‖A+(B+R)‖≤_ at h
  change ‖A+B‖≤_
  calc
    _ = ‖(A+(B+R))-R‖ := by rw [← add_assoc,add_sub_cancel_right]
    _ ≤ _ := by
      have he := (norm_sub_le (A+(B+R)) R).trans (add_le_add h (order_integral hY₁ v a (V86.V1nd χ)))
      simpa only [add_mul] using he

theorem principal_mellin :
    ∃ E M : ℝ, 0<E ∧ 1≤M ∧ ∀ {Y : ℕ}, 16≤Y → ∀ v U : ℝ, 2≤U →
      ‖vmTwist Y (fun k => weight ((k:ℝ)/Y)) v (1 : DirichletCharacter ℂ 1) +
        mellinSum (Vx.V3b U) (fun j => j.val.1) Y v‖ ≤
      (E*Real.sqrt Y + (2496/Real.log (14/13))*(Y:ℝ)^2*Real.log (U+2)/U + 1/8) *
        (M*((Y:ℝ)⁻¹+2*Real.pi*|v|)^2) * ((Y:ℝ)-1) := by
  obtain ⟨E,hE,H⟩ := zeta_formula
  obtain ⟨M,hM,hD⟩ := packet_bound
  refine ⟨E,M,hE,hM,?_⟩
  intro Y hY v U hU
  have hY₁ : 1≤Y := by omega
  let F := packet Y v
  obtain ⟨hL,hL'⟩ := packet_left hY v
  have h := H hY₁ F hL hL' (fun x _ => hD hY₁ v x) hU
  have hd := discrete_pole hY₁ F (packet_at_zero Y v) hL hL' (fun x _ => hD hY₁ v x)
  have hc : Continuous F.f := continuous_iff_continuousAt.mpr fun x => (F.first x).continuousAt
  simp_rw [sub_mul,one_mul] at h
  rw [intervalIntegral.integral_sub (mellin_integrable _ _ hY₁ F) (hc.intervalIntegrable _ _)] at h
  rw [principal_sample]
  let A := ∑ k ∈ range (Y+1),V1n k*F.f k
  let S := ∑ k ∈ range (Y+1),F.f k
  let B := mellinSum (Vx.V3b U) (fun j => j.val.1) Y v
  let I := ∫ x in (1:ℝ)..(Y:ℝ),F.f x
  change ‖A + (B-I)‖≤_ at h
  change ‖S-I‖≤_ at hd
  change ‖A-S+B‖≤_
  calc
    _ = ‖(A+(B-I))-(S-I)‖ := by congr 1; ring
    _ ≤ ‖A+(B-I)‖+‖S-I‖ := norm_sub_le _ _
    _ ≤ _ := (add_le_add h hd).trans_eq (by ring)

noncomputable def physical {ι : Type*} (s : Finset ι) (ρ : ι → ℂ) (Y : ℕ) (x : ℝ) : ℂ :=
  amp Y x*(∑ i ∈ s,(x:ℂ)^(ρ i-1))

theorem amp_support {Y : ℕ} (hY : 1≤Y) {x : ℝ} (hx : amp Y x≠0) :
    x ∈ Set.Ioc ((Y:ℝ)/6) (4*((Y:ℝ)/6)) := by
  have hy : 0<(Y:ℝ) := by exact_mod_cast hY
  have h {t : ℝ} (ht : t<3/16 ∨ 9/16<t) : weight t=0 := by simp [weight,(bump_off ht).1]
  constructor
  · by_contra! H
    exact hx (h (Or.inl ((div_lt_iff₀ hy).2 (by linarith))))
  · by_contra! H
    exact hx (h (Or.inr ((lt_div_iff₀ hy).2 (by linarith))))

theorem physical_support {ι : Type*} {s : Finset ι} {ρ : ι → ℂ} {Y : ℕ} (hY : 1≤Y) :
    Function.support (physical s ρ Y) ⊆ Set.Ioc ((Y:ℝ)/6) (4*((Y:ℝ)/6)) := by
  intro x hx
  apply amp_support hY
  intro hz
  exact hx (by simp [physical,hz])

open scoped ContDiff SchwartzMap FourierTransform

theorem cpow_smooth {x : ℝ} (hx : 0<x) (z : ℂ) :
    ContDiffAt ℝ ∞ (fun t : ℝ => (t:ℂ)^z) x := by
  have hl : ContDiffAt ℝ ∞ (fun t : ℝ => (Real.log t:ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (Real.contDiffAt_log.2 hx.ne')
  apply (hl.mul (g:=fun _ => z) contDiffAt_const).cexp.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with y hy
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'),Complex.ofReal_log hy.le]

theorem physical_smooth {ι : Type*} (s : Finset ι) (ρ : ι → ℂ) {Y : ℕ} (hY : 1≤Y) :
    ContDiff ℝ ∞ (physical s ρ Y) := by
  have hy : 0<(Y:ℝ) := by exact_mod_cast hY
  have ha : ContDiff ℝ ∞ (amp Y) :=
    Complex.ofRealCLM.contDiff.comp (bump.contDiff.comp (contDiff_id.div_const (Y:ℝ)))
  apply contDiff_iff_contDiffAt.2
  intro x
  by_cases hp : 0<x
  · exact ha.contDiffAt.mul (ContDiffAt.sum fun i _ => cpow_smooth hp (ρ i-1))
  · apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (by linarith : x<(Y:ℝ)/6)] with y hy'
    by_contra hn
    exact hy'.not_ge (physical_support (s:=s) (ρ:=ρ) hY hn).1.le

noncomputable def schwartz {ι : Type*} (s : Finset ι) (ρ : ι → ℂ) {Y : ℕ} (hY : 1≤Y) :
    𝓢(ℝ,ℂ) :=
  (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((physical_support (s:=s) (ρ:=ρ) hY).trans Set.Ioc_subset_Icc_self)).toSchwartzMap (physical_smooth s ρ hY)

theorem fourier_identity {ι : Type*} (s : Finset ι) (ρ : ι → ℂ) {Y : ℕ} (hY : 16≤Y) (v : ℝ) :
    mellinSum s ρ Y v = (𝓕 (schwartz s ρ (by omega : 1≤Y))) (-v) := by
  have hy : 16≤(Y:ℝ) := by exact_mod_cast hY
  have hid (x : ℝ) :
      (∑ i ∈ s,(x:ℂ)^(ρ i-1))*(packet Y v).f x =
        Complex.exp (((-2*Real.pi*x*(-v):ℝ):ℂ)*Complex.I)*physical s ρ Y x := by
    rw [packet_val]; unfold physical amp phase
    rw [show -2*Real.pi*x*(-v)=2*Real.pi*(x*v) by ring]
    ring
  rw [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  unfold mellinSum
  simp_rw [hid]
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro x hx
  have hp : x ∈ Function.support (physical s ρ Y) := right_ne_zero_of_mul hx
  obtain ⟨lo,hi⟩ := physical_support (by omega : 1≤Y) hp
  exact ⟨by linarith,by linarith⟩

theorem fourier_helper {ι : Type*} (s : Finset ι) (ρ : ι → ℂ) {Y : ℕ} (hY : 16≤Y) {r : ℝ} (hr : 0≤r) :
    (∫ v in -r..r, ‖mellinSum s ρ Y v‖^2) ≤
      ∫ x in (Y:ℝ)/6..4*((Y:ℝ)/6), ‖physical s ρ Y x‖^2 := by
  let P := schwartz s ρ (by omega : 1≤Y)
  have hId (v : ℝ) : mellinSum s ρ Y v=(𝓕 P) (-v) := fourier_identity s ρ hY v
  simp_rw [hId]
  have hreflect : (∫ v in -r..r, ‖(𝓕 P) (-v)‖^2) = ∫ v in -r..r, ‖(𝓕 P) v‖^2 := by
    simpa only [neg_neg] using (intervalIntegral.integral_comp_neg (a:= -r) (b:=r) (fun v : ℝ => ‖(𝓕 P) v‖^2))
  rw [hreflect,intervalIntegral.integral_of_le (by linarith : -r≤r)]
  apply (setIntegral_le_integral (s:=Set.Ioc (-r) r) (OAI.Ostmann.Vci (𝓕 P))
    (Eventually.of_forall fun _ => sq_nonneg _)).trans
  rw [SchwartzMap.integral_norm_sq_fourier]
  change (∫ x : ℝ, ‖physical s ρ Y x‖^2) ≤ _
  apply le_of_eq
  symm
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro x hx
  apply physical_support (s:=s) (ρ:=ρ) (by omega : 1≤Y)
  intro hz; exact hx (by simp [hz])

theorem band_plancherel {ι : Type*} (s : Finset ι) (ρ : ι → ℂ) {Y : ℕ} (hY : 16≤Y) {r : ℝ} (hr : 0≤r) :
    (∫ v in -r..r, ‖mellinSum s ρ Y v‖^2) ≤
      ((Y:ℝ)/6)⁻¹^2 * ∫ x in (Y:ℝ)/6..4*((Y:ℝ)/6), ‖∑ i ∈ s,(x:ℂ)^(ρ i)‖^2 := by
  let X := (Y:ℝ)/6
  have hy : 16≤(Y:ℝ) := by exact_mod_cast hY
  have hX : 0<X := by dsimp [X]; linarith
  have hle : X≤4*X := by linarith
  apply (fourier_helper s ρ hY hr).trans
  have hc : ContinuousOn (fun x : ℝ => ∑ i ∈ s,(x:ℂ)^ρ i) (Set.Icc X (4*X)) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    exact tendsto_finsetSum s fun i _ => Complex.continuousAt_ofReal_cpow_const x (ρ i) (Or.inr (by linarith [hx.1]))
  have hi : IntervalIntegrable (fun x : ℝ => ‖∑ i ∈ s,(x:ℂ)^ρ i‖^2) volume X (4*X) :=
    (hc.norm.pow 2).intervalIntegrable_of_Icc hle
  change _ ≤ X⁻¹^2 * ∫ x in X..4*X, ‖∑ i ∈ s,(x:ℂ)^ρ i‖^2
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hle
    ((((physical_smooth s ρ (by omega : 1≤Y)).continuous.norm).pow 2).intervalIntegrable _ _)
    (hi.const_mul _)
  intro x hx
  have hp : 0<x := hX.trans_le hx.1
  have hpow (i : ι) : (x:ℂ)^(ρ i-1)=(x:ℂ)^(ρ i)*(x:ℂ)⁻¹ := by
    rw [Complex.cpow_sub _ _ (by exact_mod_cast hp.ne'),Complex.cpow_one,div_eq_mul_inv]
  have hnorm : ‖physical s ρ Y x‖ ≤ X⁻¹ * ‖∑ i ∈ s,(x:ℂ)^ρ i‖ := by
    simp only [physical,hpow,← Finset.sum_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hp.le]
    calc
      _ ≤ 1*(‖∑ i ∈ s,(x:ℂ)^ρ i‖*X⁻¹) := mul_le_mul (weight_le _) (mul_le_mul_of_nonneg_left
          (inv_anti₀ hX hx.1) (norm_nonneg _)) (by positivity) zero_le_one
      _ = _ := by ring
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (mul_pow _ _ _)

open OAI.Ostmann

theorem rescale_schur {ι : Type*} (s : Finset ι) (ρ : ι → ℂ) {Y : ℕ} (hY : 16≤Y) {A : ℝ}
    (hA : 0≤A) (hr : ∀ i ∈ s, 1/2≤(ρ i).re) :
    ((Y:ℝ)/6)⁻¹^2 * (A*((Y:ℝ)/6)^3*∑ i ∈ s, ((Y:ℝ)/6)^(2*(ρ i).re-2)) ≤
      A*∑ i ∈ s, (Y:ℝ)^(2*(ρ i).re-1) := by
  let X := (Y:ℝ)/6
  have hy : 16≤(Y:ℝ) := by exact_mod_cast hY
  have hx : 0<X := by dsimp [X]; linarith
  have hxy : X≤(Y:ℝ) := by dsimp [X]; linarith
  change X⁻¹^2*(A*X^3*_)≤_
  calc
    _ = A*(X*∑ i ∈ s, X^(2*(ρ i).re-2)) := by field_simp; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hA
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro i hi
      calc
        _ = X^(2*(ρ i).re-1) := by rw [mul_comm,← Real.rpow_add_one hx.ne']; congr 1; ring
        _ ≤ _ := Real.rpow_le_rpow hx.le hxy (by linarith [hr i hi])

theorem character_band (Q : ℕ) (hQ : 1≤Q) {Y : ℕ} (hY : 16≤Y) {T r : ℝ}
    (hT : 2≤T) (hr : 0≤r) (χ : PrimitiveComplexCharacter) (hq : χ.modulus≤Q)
    (s : Finset ℕ) (hs : s⊆(V1 χ).V14 T) (hre : ∀ i ∈ s, 1/2≤((V1 χ).zeros i).re) :
    (∫ v in -r..r, ‖mellinSum s (V1 χ).zeros Y v‖^2) ≤
      ((20800/Real.log (14/13))*(Real.log ((Q:ℝ)*T))^2) *
        ∑ i ∈ s, (Y:ℝ)^(2*((V1 χ).zeros i).re-1) := by
  let X := (Y:ℝ)/6
  have hy : 16≤(Y:ℝ) := by exact_mod_cast hY
  have hx : 0<X := by dsimp [X]; linarith
  have hm := Vtb.V1mc Q hQ X T 1 hx hT χ hq s hs hre (fun _ => 1) (by simp)
  simp only [one_pow,mul_one,one_mul] at hm
  apply (band_plancherel s (V1 χ).zeros hY hr).trans
  apply (mul_le_mul_of_nonneg_left hm (sq_nonneg X⁻¹)).trans
  apply le_trans _ (rescale_schur s (V1 χ).zeros hY (show 0≤20800/Real.log (14/13)*(Real.log ((Q:ℝ)*T))^2 by positivity) hre)
  dsimp [X]; exact le_of_eq (by ring)

theorem zeta_band {Y : ℕ} (hY : 16≤Y) {T r : ℝ} (hT : 2≤T) (hr : 0≤r)
    (s : Finset Vx.V1o) (ht : ∀ j ∈ s, |j.val.1.im|≤T) (hre : ∀ j ∈ s, 1/2≤j.val.1.re) :
    (∫ v in -r..r, ‖mellinSum s (fun j => j.val.1) Y v‖^2) ≤
      ((33800/Real.log (14/13))*(Real.log T)^2) * ∑ j ∈ s, (Y:ℝ)^(2*j.val.1.re-1) := by
  let X := (Y:ℝ)/6
  have hy : 16≤(Y:ℝ) := by exact_mod_cast hY
  have hx : 0<X := by dsimp [X]; linarith
  have hm := Vqu.V1c8 X T 1 hx hT s ht hre (fun _ => 1) (by simp)
  simp only [one_pow,mul_one,one_mul] at hm
  apply (band_plancherel s (fun j => j.val.1) hY hr).trans
  apply (mul_le_mul_of_nonneg_left hm (sq_nonneg X⁻¹)).trans
  apply le_trans _ (rescale_schur s (fun j => j.val.1) hY (show 0≤33800/Real.log (14/13)*(Real.log T)^2 by positivity) hre)
  dsimp [X]; exact le_of_eq (by ring)

/-- A fixed mesh is enough: losing 1/960 in the exponent costs only one
quarter of the proved 1/240 saving. Include the endpoint seven eighths. -/
noncomputable def grid (j : ℕ) : ℝ := 1/2+(j:ℝ)/1920

theorem grid_cover {b : ℝ} (hlo : 1/2≤b) (hhi : b≤7/8) :
    ∃ j ∈ range 721, grid j≤b ∧ b≤grid j+1/1920 := by
  let t := (b-1/2)*1920
  have h₀ : 0≤t := by dsimp [t]; linarith
  have h₁ : t≤720 := by dsimp [t]; linarith
  let j := ⌊t⌋₊
  have hj : j≤720 := Nat.floor_le_of_le (by exact_mod_cast h₁ : t≤((720:ℕ):ℝ))
  have hf : (j:ℝ)≤t := Nat.floor_le h₀
  have hf' : t<(j:ℝ)+1 := Nat.lt_floor_add_one t
  refine ⟨j,mem_range.mpr (by omega),?_⟩
  unfold grid; dsimp [t] at hf hf'
  constructor <;> linarith

theorem grid_bounds {j : ℕ} (hj : j ∈ range 721) : 1/2≤grid j ∧ grid j≤7/8 := by
  have h : j≤720 := Nat.le_of_lt_succ (mem_range.mp hj)
  have hr : (j:ℝ)≤720 := by exact_mod_cast h
  unfold grid; constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) j]

noncomputable def spectralBin (X b : ℝ) (j : ℕ) : ℝ :=
  if grid j≤b then X^(2*grid j-1) else 0

theorem spectralBin_nonneg {X : ℝ} (hx : 0≤X) (b : ℝ) (j : ℕ) : 0 ≤ spectralBin X b j := by
  unfold spectralBin; split_ifs <;> positivity

theorem grid_dominate {X b : ℝ} (hx : 1≤X) (hlo : 1/2≤b) (hhi : b≤7/8) :
    X^(2*b-1) ≤ X^(1/960:ℝ)*∑ j ∈ range 721,spectralBin X b j := by
  obtain ⟨j,hj,hl,hr⟩ := grid_cover hlo hhi
  have hp : 0<X := by linarith
  have hsingle := single_le_sum (s:=range 721) (f:=spectralBin X b)
    (fun k _ => spectralBin_nonneg hp.le b k) hj
  calc
    _ ≤ X^(1/960+(2*grid j-1)) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    _ = X^(1/960:ℝ)*spectralBin X b j := by rw [Real.rpow_add hp,spectralBin,ite_eq_left hl]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsingle (Real.rpow_nonneg hp.le _)

theorem bin_le_count {X T : ℝ} (hx : 0≤X) (χ : PrimitiveComplexCharacter) (s : Finset ℕ)
    (hs : s⊆(V1 χ).V14 T) (j : ℕ) :
    (∑ i ∈ s,spectralBin X ((V1 χ).zeros i).re j) ≤ X^(2*grid j-1)*((V1 χ).count (grid j) T) := by
  apply (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => spectralBin_nonneg hx _ j)).trans_eq
  simp only [spectralBin,← sum_filter,ComplexZeroEnumeration.count,sum_const,nsmul_eq_mul]
  ring

theorem middle_weight :
    ∃ C : ℝ, 0<C ∧ ∀ {X T : ℝ} {Q : ℕ}, 1≤X → 1≤Q → 2≤T → (Q:ℝ)^2*T≤X^(59/80:ℝ) →
      ∀ (F : Finset PrimitiveComplexCharacter), (∀ χ ∈ F, χ.modulus≤Q) →
      ∀ (s : PrimitiveComplexCharacter → Finset ℕ), (∀ χ ∈ F, s χ⊆(V1 χ).V14 T) →
      (∀ χ ∈ F, ∀ i ∈ s χ, 1/2≤((V1 χ).zeros i).re ∧ ((V1 χ).zeros i).re≤7/8) →
      (∑ χ ∈ F, ∑ i ∈ s χ,X^(2*((V1 χ).zeros i).re-1)) ≤
        C*X^(319/320:ℝ)*(Real.log X)^13 := by
  obtain ⟨C,hC,H⟩ := counted_band
  refine ⟨721*C,by positivity,?_⟩
  intro X T Q hx hQ hT hQT F hF s hs hr
  have hp : 0<X := by linarith
  let B (χ : PrimitiveComplexCharacter) (j : ℕ) := ∑ i ∈ s χ,spectralBin X ((V1 χ).zeros i).re j
  have hlocal (χ : PrimitiveComplexCharacter) (hχ : χ ∈ F) :
      (∑ i ∈ s χ,X^(2*((V1 χ).zeros i).re-1)) ≤ X^(1/960:ℝ)*∑ j ∈ range 721,B χ j := by
    calc
      _ ≤ ∑ i ∈ s χ,X^(1/960:ℝ)*∑ j ∈ range 721,spectralBin X ((V1 χ).zeros i).re j :=
        sum_le_sum fun i hi => grid_dominate hx (hr χ hχ i hi).1 (hr χ hχ i hi).2
      _ = _ := by rw [← mul_sum,Finset.sum_comm]
  have hj (j : ℕ) (h : j ∈ range 721) :
      ∑ χ ∈ F,B χ j ≤ C*X^(239/240:ℝ)*(Real.log X)^13 := by
    calc
      _ ≤ ∑ χ ∈ F,X^(2*grid j-1)*((V1 χ).count (grid j) T:ℝ) :=
        sum_le_sum fun χ hχ => bin_le_count hp.le χ _ (hs χ hχ) j
      _ = _ := (Finset.mul_sum ..).symm
      _ ≤ _ := H hx hQ hT (grid_bounds h).1 (grid_bounds h).2 hQT F hF
  calc
    _ ≤ ∑ χ ∈ F,X^(1/960:ℝ)*∑ j ∈ range 721,B χ j := sum_le_sum hlocal
    _ = X^(1/960:ℝ)*∑ j ∈ range 721,∑ χ ∈ F,B χ j := by rw [← mul_sum,Finset.sum_comm]
    _ ≤ X^(1/960:ℝ)*∑ _j ∈ range 721,(C*X^(239/240:ℝ)*(Real.log X)^13) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hj) (Real.rpow_nonneg hp.le _)
    _ = _ := by
      simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
      rw [show (319/320:ℝ)=1/960+239/240 by norm_num,Real.rpow_add hp]; ring

theorem middle_family :
    ∃ C : ℝ, 0<C ∧ ∀ {Y Q : ℕ} {T : ℝ}, 16≤Y → 1≤Q → 2≤T → (Q:ℝ)^2*T≤(Y:ℝ)^(59/80:ℝ) →
      ∀ (F : Finset PrimitiveComplexCharacter), (∀ χ ∈ F, χ.modulus≤Q) →
      ∀ (s : PrimitiveComplexCharacter → Finset ℕ), (∀ χ ∈ F, s χ⊆(V1 χ).V14 T) →
      (∀ χ ∈ F, ∀ i ∈ s χ, 1/2≤((V1 χ).zeros i).re ∧ ((V1 χ).zeros i).re≤7/8) →
      ∀ (r : PrimitiveComplexCharacter → ℝ), (∀ χ ∈ F, 0≤r χ) →
      (∑ χ ∈ F,∫ v in -r χ..r χ, ‖mellinSum (s χ) (V1 χ).zeros Y v‖^2) ≤
        C*(Y:ℝ)^(319/320:ℝ)*(Real.log Y)^15 := by
  obtain ⟨C,hC,H⟩ := middle_weight
  let A := 20800 / Real.log (14/13)
  have hA : 0<A := by dsimp [A]; positivity
  refine ⟨A*C,by positivity,?_⟩
  intro Y Q T hY hQ hT hQT F hF s hs hre r hr
  have hx : 1≤(Y:ℝ) := by exact_mod_cast (show 1≤Y by omega)
  have hq : 1≤(Q:ℝ) := by exact_mod_cast hQ
  have h1 : 1≤(Q:ℝ)*T := one_le_mul_of_one_le_of_one_le hq (by linarith)
  have hm : (Q:ℝ)*T≤Y := calc
    _ ≤ (Q:ℝ)^2*T := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((Q:ℝ)-1)]) (by linarith)
    _ ≤ _ := hQT
    _ ≤ _ := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (59/80:ℝ)≤1)
  have hl := pow_le_pow_left₀ (Real.log_nonneg h1) (Real.log_le_log (by linarith only [h1]) hm) 2
  let W := ∑ χ ∈ F,∑ i ∈ s χ,(Y:ℝ)^(2*((V1 χ).zeros i).re-1)
  have h0 : 0≤W := sum_nonneg fun _ _ => sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc
    _ ≤ ∑ χ ∈ F, (A*Real.log ((Q:ℝ)*T)^2)*∑ i ∈ s χ,(Y:ℝ)^(2*((V1 χ).zeros i).re-1) :=
      sum_le_sum fun χ hχ => character_band Q hQ hY hT (hr χ hχ) χ (hF χ hχ) _ (hs χ hχ)
        (fun i hi => (hre χ hχ i hi).1)
    _ = A*Real.log ((Q:ℝ)*T)^2*W := (Finset.mul_sum ..).symm
    _ ≤ (A*Real.log Y^2)*(C*(Y:ℝ)^(319/320:ℝ)*Real.log Y^13) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hl hA.le) (H hx hQ hT hQT F hF s hs hre) h0 (by positivity)
    _ = _ := by ring

noncomputable def jet : ℕ → ℝ → ℝ
  | 0 => bump
  | j+1 => deriv (jet j)

theorem jet_smooth (j : ℕ) : ContDiff ℝ ∞ (jet j) := by
  induction j with
  | zero => exact bump.contDiff
  | succ j ih => exact (contDiff_infty_iff_deriv.mp ih).2

theorem jet_support (j : ℕ) : tsupport (jet j) ⊆ tsupport (bump : ℝ → ℝ) := by
  induction j with
  | zero => exact Set.Subset.rfl
  | succ j ih => exact tsupport_deriv_subset.trans ih

theorem jet_bound (j : ℕ) : ∃ C : ℝ, 0<C ∧ ∀ x, ‖jet j x‖≤C := by
  have h : HasCompactSupport (jet j) := bump.hasCompactSupport.mono' ((subset_tsupport _).trans (jet_support j))
  obtain ⟨C,hC⟩ := h.exists_bound_of_continuous (jet_smooth j).continuous
  exact ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun x => (hC x).trans (le_max_right _ _)⟩

theorem jet_off (j : ℕ) {x : ℝ} (h : x<3/16 ∨ 9/16<x) : jet j x=0 := by
  by_contra hn
  have hx := jet_support j (subset_tsupport (jet j) hn)
  rw [bump.tsupport_eq,Metric.mem_closedBall,Real.dist_eq,abs_le] at hx
  change -(3/16:ℝ)≤x-3/8 ∧ x-3/8≤3/16 at hx
  rcases h with h|h <;> linarith [hx.1,hx.2]

noncomputable def modJet (j Y : ℕ) (v x : ℝ) : ℂ := (jet j (x/Y):ℂ)*wave v x

theorem modJet_zero (Y : ℕ) (v x : ℝ) : modJet 0 Y v x=(packet Y v).f x := rfl

theorem modJet_cont (j Y : ℕ) (v : ℝ) : Continuous (modJet j Y v) :=
  (Complex.continuous_ofReal.comp ((jet_smooth j).continuous.comp (continuous_id.div_const _))).mul
    (continuous_iff_continuousAt.mpr fun x => (wave_deriv v x).continuousAt)

theorem modJet_ends (j : ℕ) {Y : ℕ} (hY : 16≤Y) (v : ℝ) : modJet j Y v 1=0 ∧ modJet j Y v Y=0 := by
  have hy : 16≤(Y:ℝ) := by exact_mod_cast hY
  have hp : 0<(Y:ℝ) := by linarith
  have hleft : 1/(Y:ℝ)<3/16 := (div_lt_iff₀ hp).mpr (by linarith)
  have h₁ := jet_off j (Or.inl hleft)
  rw [one_div] at h₁
  simp [modJet,h₁,div_self hp.ne',jet_off j (x:=1) (Or.inr (by norm_num))]

theorem modJet_deriv (j Y : ℕ) (v x : ℝ) : HasDerivAt (modJet j Y v)
    ((Y:ℂ)⁻¹*modJet (j+1) Y v x + frequency v * modJet j Y v x) x := by
  have hd := ((contDiff_infty_iff_deriv.mp (jet_smooth j)).1 (x/Y)).hasDerivAt
  have he : HasDerivAt (fun t : ℝ => (jet j (t/Y):ℂ)) ((jet (j+1) (x/Y):ℂ)/(Y:ℂ)) x := by
    simpa [jet,div_eq_mul_inv] using! (hd.comp x ((hasDerivAt_id x).div_const (Y:ℝ))).ofReal_comp
  convert he.mul (wave_deriv v x) using 1
  · rfl
  · unfold modJet; ring

noncomputable def densityJet (j Y : ℕ) (v : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  (x:ℂ)^(z-1)*modJet j Y v x

noncomputable def moment (j Y : ℕ) (v : ℝ) (z : ℂ) : ℂ :=
  ∫ x in (1:ℝ)..(Y:ℝ), densityJet j Y v z x

theorem densityJet_int (j : ℕ) {Y : ℕ} (hY : 1≤Y) (v : ℝ) (z : ℂ) :
    IntervalIntegrable (densityJet j Y v z) volume (1:ℝ) Y := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  exact ((Complex.continuousAt_ofReal_cpow_const x (z-1) (Or.inr (positive_on_interval hY hx).ne')).mul
    (modJet_cont j Y v).continuousAt).continuousWithinAt

theorem moment_step (j : ℕ) {Y : ℕ} (hY : 16≤Y) (v : ℝ) (z : ℂ) (hz : z≠0) :
    z*moment j Y v z = -((Y:ℂ)⁻¹*moment (j+1) Y v (z+1) + frequency v * moment j Y v (z+1)) := by
  have hY' : 1≤Y := by omega
  let D (x : ℝ) := (Y:ℂ)⁻¹*modJet (j+1) Y v x+frequency v*modJet j Y v x
  have hi : IntervalIntegrable (fun x : ℝ => z*(x:ℂ)^(z-1)) volume (1:ℝ) Y := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const x (z-1)
      (Or.inr (positive_on_interval hY' hx).ne'))).continuousWithinAt
  have hD : Continuous D := (continuous_const.mul (modJet_cont (j+1) Y v)).add
    (continuous_const.mul (modJet_cont j Y v))
  have h := intervalIntegral.integral_deriv_mul_eq_sub (a:=(1:ℝ)) (b:=(Y:ℝ))
    (u:=fun x : ℝ => (x:ℂ)^z) (v:=modJet j Y v) (u':=fun x : ℝ => z*(x:ℂ)^(z-1)) (v':=D)
    (fun x hx => hasDerivAt_ofReal_cpow_const (positive_on_interval hY' hx).ne' hz)
    (fun x _ => modJet_deriv j Y v x) hi (hD.intervalIntegrable _ _)
  have e (x : ℝ) : z*(x:ℂ)^(z-1)*modJet j Y v x + (x:ℂ)^z * D x =
      z*densityJet j Y v z x + ((Y:ℂ)⁻¹*densityJet (j+1) Y v (z+1) x + frequency v * densityJet j Y v (z+1) x) := by
    simp only [densityJet,add_sub_cancel_right,D]; ring
  simp_rw [e] at h
  have hi₀ : IntervalIntegrable (fun x => z*densityJet j Y v z x) volume (1:ℝ) Y :=
    (densityJet_int j hY' v z).const_mul z
  have hi₁ : IntervalIntegrable (fun x => (Y:ℂ)⁻¹*densityJet (j+1) Y v (z+1) x) volume (1:ℝ) Y :=
    (densityJet_int _ hY' v (z+1)).const_mul _
  have hi₂ : IntervalIntegrable (fun x => frequency v*densityJet j Y v (z+1) x) volume (1:ℝ) Y :=
    (densityJet_int j hY' v (z+1)).const_mul _
  rw [intervalIntegral.integral_add hi₀ (hi₁.add hi₂),intervalIntegral.integral_add hi₁ hi₂] at h
  simp only [intervalIntegral.integral_const_mul,(modJet_ends j hY v).1,(modJet_ends j hY v).2,
    mul_zero,sub_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem moment_crude (j : ℕ) : ∃ C : ℝ, 0<C ∧ ∀ {Y : ℕ}, 16≤Y → ∀ v : ℝ, ∀ ρ : ℂ, ρ.re≤1 →
    ∀ k : ℕ, ‖moment j Y v (ρ+k)‖≤C*(Y:ℝ)^(k+1) := by
  obtain ⟨C,hC,H⟩ := jet_bound j
  refine ⟨C,hC,?_⟩
  intro Y hY v ρ hρ k
  have hy : 16≤(Y:ℝ) := by exact_mod_cast hY
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(1:ℝ)) (b:=(Y:ℝ))
    (f:=densityJet j Y v (ρ+k)) (C:=C*(Y:ℝ)^k) (fun x hx => by
      rw [Set.uIoc_of_le (by linarith : (1:ℝ)≤Y)] at hx
      have hp : 0<x := by linarith [hx.1]
      have hh : x^((ρ+(k:ℂ)-1).re)≤(Y:ℝ)^k := calc
        _ ≤ x^(k:ℝ) := Real.rpow_le_rpow_of_exponent_le hx.1.le (by simp; linarith)
        _ ≤ _ := by rw [Real.rpow_natCast]; exact pow_le_pow_left₀ hp.le hx.2 k
      simp only [densityJet,modJet,norm_mul,norm_wave,mul_one,Complex.norm_real,
        Complex.norm_cpow_eq_rpow_re_of_pos hp]
      exact (mul_le_mul hh (H _) (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _))
  rw [abs_of_nonneg (by linarith : 0≤(Y:ℝ)-1)] at hi
  apply hi.trans
  rw [pow_succ,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Each integration by parts trades a factor of |Im ρ| for at most
1+Y‖2πiv‖.  The constants do not depend on k, Y, ρ or v. -/
theorem moment_decay (d j : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ {Y : ℕ}, 16≤Y → ∀ v : ℝ, ∀ ρ : ℂ, ρ.re≤1 → 0 < |ρ.im| →
    ∀ k : ℕ, ‖moment j Y v (ρ+k)‖ ≤ C*(Y:ℝ)^(k+1)*((1+(Y:ℝ)*‖frequency v‖)/|ρ.im|)^d := by
  induction d generalizing j with
  | zero => simpa using moment_crude j |>.imp (fun C h => ⟨h.1,fun hY v ρ hr _ k => h.2 hY v ρ hr k⟩)
  | succ d ih =>
    obtain ⟨A,hA,HA⟩ := ih (j+1)
    obtain ⟨B,hB,HB⟩ := ih j
    let C := max A B
    have hC : 0<C := hA.trans_le (le_max_left _ _)
    refine ⟨C,hC,?_⟩
    intro Y hY v ρ hr hg k
    let X := (Y:ℝ)
    let G := |ρ.im|
    let W := ‖frequency v‖
    let R := (1+X*W)/G
    have hx : 0<X := by dsimp [X]; exact_mod_cast (show 0<Y by omega)
    have hW : 0≤W := norm_nonneg _
    have hG : 0<G := hg
    have hR : 0≤R := by dsimp [R]; positivity
    have hn : G≤‖ρ+(k:ℂ)‖ := by simpa [G] using Complex.abs_im_le_norm (ρ+(k:ℂ))
    have hz : ρ+(k:ℂ)≠0 := norm_ne_zero_iff.mp (hG.trans_le hn).ne'
    have hstep := congrArg norm (moment_step j hY v (ρ+k) hz)
    simp only [norm_mul,norm_neg] at hstep
    have hcast : ρ+(k:ℂ)+1=ρ+((k+1:ℕ):ℂ) := by push_cast; ring
    rw [hcast] at hstep
    have h₁ : ‖moment (j+1) Y v (ρ+((k+1:ℕ):ℂ))‖≤C*X^((k+1)+1)*R^d :=
      (HA hY v ρ hr hg (k+1)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left A B) (by positivity)) (by positivity))
    have h₂ : ‖moment j Y v (ρ+((k+1:ℕ):ℂ))‖≤C*X^((k+1)+1)*R^d :=
      (HB hY v ρ hr hg (k+1)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right A B) (by positivity)) (by positivity))
    change ‖moment j Y v (ρ+k)‖≤C*X^(k+1)*R^(d+1)
    apply (mul_le_mul_iff_right₀ hG).mp
    calc
      _ ≤ ‖ρ+(k:ℂ)‖*‖moment j Y v (ρ+k)‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg _)
      _ = _ := hstep
      _ ≤ _ := norm_add_le _ _
      _ ≤ X⁻¹*(C*X^((k+1)+1)*R^d)+W*(C*X^((k+1)+1)*R^d) := by
        simp only [norm_mul,norm_inv,Complex.norm_natCast]
        exact add_le_add (mul_le_mul_of_nonneg_left h₁ (inv_nonneg.mpr hx.le)) (mul_le_mul_of_nonneg_left h₂ hW)
      _ = G*(C*X^(k+1)*R^(d+1)) := by
        rw [pow_succ X (k+1),pow_succ R d]
        have hg' : G*R=1+X*W := by dsimp [R]; field_simp
        calc
          _ = C*X^(k+1)*R^d*(1+X*W) := by field_simp
          _ = _ := by rw [← hg']; ring

theorem mellin_as_sum {ι : Type*} (s : Finset ι) (ρ : ι → ℂ) {Y : ℕ} (hY : 1≤Y) (v : ℝ) :
    mellinSum s ρ Y v=∑ i ∈ s,moment 0 Y v (ρ i) := by
  unfold mellinSum moment
  simp only [sum_mul]
  apply intervalIntegral.integral_finsetSum
  intro i _
  exact densityJet_int 0 hY v (ρ i)

theorem high_integral (d : ℕ) : ∃ C : ℝ, 0<C ∧ ∀ {Y : ℕ}, 16≤Y →
    ∀ (v H : ℝ), 0<H → ∀ {ι : Type} (s : Finset ι) (ρ : ι → ℂ),
    (∀ i ∈ s, (ρ i).re≤1 ∧ H ≤ |(ρ i).im|) →
    ‖mellinSum s ρ Y v‖ ≤ (s.card:ℝ)*(C*(Y:ℝ)*((1+(Y:ℝ)*‖frequency v‖)/H)^d) := by
  obtain ⟨C,hC,h⟩ := moment_decay d 0
  refine ⟨C,hC,?_⟩
  intro Y hY v H hH ι s ρ hs
  rw [mellin_as_sum _ _ (by omega : 1≤Y)]
  apply (norm_sum_le _ _).trans
  have he (i : ι) (hi : i ∈ s) :
      ‖moment 0 Y v (ρ i)‖≤C*(Y:ℝ)*((1+(Y:ℝ)*‖frequency v‖)/H)^d := by
    have h₁ := h hY v (ρ i) (hs i hi).1 (hH.trans_le (hs i hi).2) 0
    simp only [Nat.cast_zero,add_zero,zero_add,pow_one] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (by positivity) hH (hs i hi).2) d) (by positivity))
  exact (sum_le_sum he).trans_eq (by simp)

noncomputable def highCut (Y : ℕ) (B : ℝ) : ℝ := (Y:ℝ)^(1/480:ℝ)*B
noncomputable def rieszCut (Y : ℕ) : ℝ := (Y:ℝ)^4

theorem tail_log {X q : ℝ} (hx : 2≤X) (hq : 1≤q) (hqX : q≤X) :
    Real.log (q*(X^4+2)) ≤ 6*X := by
  have hp : 0<X := by linarith
  have hq' : 0<q := by linarith
  have h₂ : 2≤X^4 := le_trans hx (le_self_pow₀ (by linarith) (by decide : (4:ℕ)≠0))
  have hm : q*(X^4+2)≤2*X^5 := calc
    _ ≤ X*(2*X^4) := mul_le_mul hqX (by linarith) (by positivity) hp.le
    _ = _ := by ring
  calc
    _ ≤ Real.log (2*X^5) := Real.log_le_log (by positivity) hm
    _ = Real.log 2 + 5*Real.log X := by rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]; norm_num
    _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2), Real.log_le_sub_one_of_pos hp]

open OAI.Ostmann

theorem character_cut_card {Y : ℕ} (hY : 16≤Y) (χ : PrimitiveComplexCharacter) (hq : χ.modulus≤Y)
    (s : Finset ℕ) (hs : s⊆(V1 χ).V14 (rieszCut Y)) :
    (s.card:ℝ)≤(384/Real.log (14/13))*(Y:ℝ)^5 := by
  let X := (Y:ℝ)
  have hx : 16≤X := by dsimp [X]; exact_mod_cast hY
  have hx1 : 1≤X := by linarith
  have hp : 0<X := by linarith
  have hq₁ : 1≤(χ.modulus:ℝ) := by exact_mod_cast χ.positive
  have hqX : (χ.modulus:ℝ)≤X := by dsimp [X]; exact_mod_cast hq
  have hD : 0≤32/Real.log (14/13) := by positivity
  have h₁ : X^4+1≤2*X^4 := by linarith [one_le_pow₀ hx1 (n:=4)]
  have hb := (V1 χ).Vd8 (V52 χ) (rieszCut Y) (by dsimp [rieszCut]; positivity)
  rw [(V1 χ).Vgd] at hb
  apply (show (s.card:ℝ)≤(((V1 χ).V14 (rieszCut Y)).card:ℝ) by exact_mod_cast card_le_card hs).trans hb |>.trans
  change (32/Real.log (14/13))*(X^4+1)*Real.log ((χ.modulus:ℝ)*(X^4+2))≤_
  calc
    _ ≤ (32/Real.log (14/13))*(2*X^4)*(6*X) := mul_le_mul
      (mul_le_mul_of_nonneg_left h₁ hD) (tail_log (by linarith) hq₁ hqX)
      (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq₁ (by linarith [one_le_pow₀ hx1 (n:=4)])))
      (by positivity)
    _ = _ := by change _=384/Real.log (14/13)*X^5; ring

theorem zeta_cut_card {Y : ℕ} (hY : 16≤Y) (s : Finset Vx.V1o) (hs : s⊆Vx.V3b (rieszCut Y)) :
    (s.card:ℝ)≤(468/Real.log (14/13))*(Y:ℝ)^5 := by
  let X := (Y:ℝ)
  have hx : 16≤X := by dsimp [X]; exact_mod_cast hY
  have hp : 0<X := by linarith
  have ht : 2≤rieszCut Y := by
    change 2≤X^4
    exact (by linarith : 2≤X).trans (le_self_pow₀ (by linarith) (by decide : (4:ℕ)≠0))
  have hlog : Real.log (rieszCut Y) ≤ 6*X := by
    change Real.log (X^4)≤_
    rw [Real.log_pow]; norm_num
    linarith [Real.log_le_sub_one_of_pos hp]
  have hh := V5s.Vhe (rieszCut Y) ht s (fun c hc => (Vx.V5l _ _).mp (hs hc))
  apply hh.trans
  calc
    _ ≤ (78/Real.log (14/13))*X^4*(6*X) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by change _=468/Real.log (14/13)*X^5; ring

/-- A single fixed order suffices all the way to the polynomial Riesz
cutoff: even the crude O(Y^5) count leaves a Y⁻² tail. -/
theorem high_on_arc : ∃ C : ℝ, 0<C ∧ ∀ {Y : ℕ}, 16≤Y → ∀ {B v A : ℝ}, 1≤B →
    (Y:ℝ)*|v|≤B → 0≤A → ∀ {ι : Type} (s : Finset ι) (ρ : ι → ℂ),
    (s.card:ℝ)≤A*(Y:ℝ)^5 →
    (∀ i ∈ s, (ρ i).re≤1 ∧ highCut Y B ≤ |(ρ i).im|) →
    ‖mellinSum s ρ Y v‖ ≤ A*C/(Y:ℝ)^2 := by
  let d : ℕ := 3840
  obtain ⟨K,hK,HK⟩ := high_integral d
  let W := 1+2*Real.pi
  have hW : 0<W := by dsimp [W]; positivity
  refine ⟨K*W^d,by positivity,?_⟩
  intro Y hY B v A hB hv hA ι s ρ hcount hs
  let X := (Y:ℝ)
  have hx : 16≤X := by dsimp [X]; exact_mod_cast hY
  have hp : 0<X := by linarith
  have hB' : 0<B := by linarith
  let L := X^(1/480:ℝ)
  have hL : 0<L := Real.rpow_pos_of_pos hp _
  have hg : 0<highCut Y B := mul_pos hL hB'
  have hratio : (1+X*‖frequency v‖)/(highCut Y B)≤W/L := by
    rw [norm_frequency,div_le_div_iff₀ hg hL]
    change (1+X*(2*Real.pi*|v|))*L≤W*(L*B)
    rw [show W*(L*B)=(W*B)*L by ring]
    apply mul_le_mul_of_nonneg_right _ hL.le
    change 1+X*(2*Real.pi*|v|)≤(1+2*Real.pi)*B
    change X*|v|≤B at hv
    linarith [mul_le_mul_of_nonneg_left hv (by positivity : 0≤2*Real.pi)]
  have hpow : L^d=X^8 := by
    change (X^(1/480:ℝ))^d=X^8
    have he : (1/480:ℝ)*(d:ℝ)=8 := by norm_num [d]
    rw [← Real.rpow_natCast (X^(1/480:ℝ)) d,← Real.rpow_mul hp.le,he]
    exact Real.rpow_ofNat _ _
  apply (HK hY v _ hg s ρ hs).trans
  calc
    _ ≤ (A*X^5)*(K*X*(W/L)^d) := mul_le_mul hcount
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio d) (by positivity))
      (by positivity) (by positivity)
    _ = A*(K*W^d)/X^2 := by rw [div_pow,hpow]; field_simp

theorem mellin_sdiff {ι : Type} [DecidableEq ι] {s t : Finset ι} (ht : t⊆s) (ρ : ι → ℂ) {Y : ℕ} (hY : 1≤Y) (v : ℝ) :
    mellinSum s ρ Y v - mellinSum t ρ Y v=mellinSum (s \ t) ρ Y v := by
  simp only [mellin_as_sum _ _ hY]
  exact sub_eq_of_eq_add (sum_sdiff ht).symm

theorem cut_order {Y : ℕ} (hY : 16≤Y) {B : ℝ} (hB : B≤(Y:ℝ)^(11/30:ℝ)) :
    highCut Y B≤rieszCut Y := by
  have hx : 1≤(Y:ℝ) := by exact_mod_cast (show 1≤Y by omega)
  have hp : 0<(Y:ℝ) := by linarith
  calc
    _ ≤ (Y:ℝ)^(1/480:ℝ)*(Y:ℝ)^(11/30:ℝ) := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = (Y:ℝ)^(1/480+11/30:ℝ) := (Real.rpow_add hp ..).symm
    _ ≤ (Y:ℝ)^(4:ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    _ = _ := Real.rpow_ofNat _ _

theorem truncate_character : ∃ C : ℝ, 0<C ∧ ∀ {Y : ℕ}, 16≤Y → ∀ {B v : ℝ}, 1≤B →
    B≤(Y:ℝ)^(11/30:ℝ) → (Y:ℝ)*|v|≤B → ∀ χ : PrimitiveComplexCharacter, χ.modulus≤Y →
    ‖mellinSum ((V1 χ).V14 (rieszCut Y)) (V1 χ).zeros Y v -
      mellinSum ((V1 χ).V14 (highCut Y B)) (V1 χ).zeros Y v‖ ≤ C/(Y:ℝ)^2 := by
  obtain ⟨K,hK,H⟩ := high_on_arc
  let A : ℝ := 384/Real.log (14/13)
  have hA : 0<A := by dsimp [A]; positivity
  refine ⟨A*K,by positivity,?_⟩
  intro Y hY B v hB hB' hv χ hχ
  let Z := V1 χ
  have ht : Z.V14 (highCut Y B) ⊆ Z.V14 (rieszCut Y) :=
    fun i hi => (Z.V2r _ i).mpr (((Z.V2r _ i).mp hi).trans (cut_order hY hB'))
  let S := Z.V14 (rieszCut Y) \ Z.V14 (highCut Y B)
  have hsub : S⊆Z.V14 (rieszCut Y) := fun i hi => (mem_sdiff.mp hi).1
  have hm (i : ℕ) (hi : i ∈ S) : (Z.zeros i).re≤1 ∧ highCut Y B ≤ |(Z.zeros i).im| :=
    ⟨(Z.in_strip i).2.le,le_of_lt (lt_of_not_ge (fun hh => (mem_sdiff.mp hi).2 ((Z.V2r _ i).mpr hh)))⟩
  have hres := H hY hB hv hA.le S Z.zeros (character_cut_card hY χ hχ S hsub) hm
  have hd : mellinSum (Z.V14 (rieszCut Y)) Z.zeros Y v - mellinSum (Z.V14 (highCut Y B)) Z.zeros Y v =
      mellinSum S Z.zeros Y v := mellin_sdiff ht Z.zeros (by omega : 1≤Y) v
  exact (congrArg norm hd).trans_le hres

theorem truncate_zeta : ∃ C : ℝ, 0<C ∧ ∀ {Y : ℕ}, 16≤Y → ∀ {B v : ℝ}, 1≤B →
    B≤(Y:ℝ)^(11/30:ℝ) → (Y:ℝ)*|v|≤B →
    ‖mellinSum (Vx.V3b (rieszCut Y)) (fun j => j.val.1) Y v -
      mellinSum (Vx.V3b (highCut Y B)) (fun j => j.val.1) Y v‖ ≤ C/(Y:ℝ)^2 := by
  obtain ⟨K,hK,H⟩ := high_on_arc
  let A : ℝ := 468/Real.log (14/13)
  have hA : 0<A := by dsimp [A]; positivity
  refine ⟨A*K,by positivity,?_⟩
  intro Y hY B v hB hB' hv
  have ht : Vx.V3b (highCut Y B) ⊆ Vx.V3b (rieszCut Y) :=
    fun i hi => (Vx.V5l _ i).mpr (((Vx.V5l _ i).mp hi).trans (cut_order hY hB'))
  let S := Vx.V3b (rieszCut Y) \ Vx.V3b (highCut Y B)
  have hsub : S⊆Vx.V3b (rieszCut Y) := fun i hi => (mem_sdiff.mp hi).1
  have hm (i : Vx.V1o) (hi : i ∈ S) : i.val.1.re≤1 ∧ highCut Y B ≤ |i.val.1.im| :=
    ⟨i.property.1.2.1.le,le_of_lt (lt_of_not_ge (fun hh => (mem_sdiff.mp hi).2 ((Vx.V5l _ i).mpr hh)))⟩
  have hres := H hY hB hv hA.le S (fun i => i.val.1) (zeta_cut_card hY S hsub) hm
  have hd : mellinSum (Vx.V3b (rieszCut Y)) (fun i => i.val.1) Y v -
      mellinSum (Vx.V3b (highCut Y B)) (fun i => i.val.1) Y v =
      mellinSum S (fun i => i.val.1) Y v := mellin_sdiff ht (fun i => i.val.1) (by omega : 1≤Y) v
  exact (congrArg norm hd).trans_le hres

/-- To the left of the critical line the trivial bound per character is
enough, because its effective height scales inversely with the conductor. -/
theorem left_energy {ι : Type*} (s : Finset ι) (ρ : ι → ℂ) {Y : ℕ} (hY : 16≤Y)
    {r : ℝ} (hr : 0≤r) (hleft : ∀ i ∈ s, (ρ i).re≤1/2) :
    (∫ v in -r..r, ‖mellinSum s ρ Y v‖^2) ≤ 12*(s.card:ℝ)^2 := by
  let X := (Y:ℝ)/6
  have hy : 16≤(Y:ℝ) := by exact_mod_cast hY
  have hx : 1≤X := by dsimp [X]; linarith
  have hp : 0<X := by linarith
  have hle : X≤4*X := by linarith
  let f (x : ℝ) := ‖∑ i ∈ s,(x:ℂ)^ρ i‖^2
  have hc : ContinuousOn (fun x : ℝ => ∑ i ∈ s,(x:ℂ)^ρ i) (Set.Icc X (4*X)) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    exact tendsto_finsetSum s fun i _ => Complex.continuousAt_ofReal_cpow_const x (ρ i) (Or.inr (by linarith [hx.1]))
  have hn (x : ℝ) (h : x ∈ Set.Icc X (4*X)) : f x≤(s.card:ℝ)^2*(4*X) := by
    have h1 := hx.trans h.1
    have hh : ‖∑ i ∈ s,(x:ℂ)^ρ i‖ ≤ (s.card:ℝ)*Real.sqrt (4*X) := calc
      _ ≤ ∑ i ∈ s,‖(x:ℂ)^ρ i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ s,Real.sqrt (4*X) := by
        apply sum_le_sum
        intro i hi
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0<x)]
        exact (Real.rpow_le_rpow_of_exponent_le h1 (hleft i hi)).trans (by rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt h.2)
      _ = _ := by simp
    apply (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  have hi := intervalIntegral.integral_mono_on (μ:=volume) hle ((hc.norm.pow 2).intervalIntegrable_of_Icc hle)
    (intervalIntegrable_const (b:=4*X) (c:=(s.card:ℝ)^2*(4*X))) hn
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  apply (band_plancherel s ρ hY hr).trans
  apply (mul_le_mul_of_nonneg_left hi (sq_nonneg X⁻¹)).trans_eq
  field_simp; ring

theorem character_left {Y : ℕ} (hY : 16≤Y) {T r : ℝ} (hT : 2≤T) (hr : 0≤r)
    (χ : PrimitiveComplexCharacter) (s : Finset ℕ) (hs : s⊆(V1 χ).V14 T)
    (hleft : ∀ i ∈ s, ((V1 χ).zeros i).re≤1/2) :
    (∫ v in -r..r, ‖mellinSum s (V1 χ).zeros Y v‖^2) ≤
      12*((32/Real.log (14/13))*(T+1)*Real.log ((χ.modulus:ℝ)*(T+2)))^2 := by
  apply (left_energy s _ hY hr hleft).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h := (V1 χ).Vd8 (V52 χ) T (by linarith)
  rw [(V1 χ).Vgd] at h
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) ((by exact_mod_cast card_le_card hs :
    (s.card:ℝ)≤(((V1 χ).V14 T).card:ℝ)).trans h) 2

theorem zeta_left {Y : ℕ} (hY : 16≤Y) {T r : ℝ} (hT : 2≤T) (hr : 0≤r)
    (s : Finset Vx.V1o) (ht : ∀ j ∈ s, |j.val.1.im|≤T) (hleft : ∀ j ∈ s, j.val.1.re≤1/2) :
    (∫ v in -r..r, ‖mellinSum s (fun j => j.val.1) Y v‖^2) ≤
      12*((78/Real.log (14/13))*T*Real.log T)^2 :=
  (left_energy s _ hY hr hleft).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (V5s.Vhe T hT s ht) 2) (by norm_num))

theorem zeta_counted_grid :
    ∃ C : ℝ, 0<C ∧ ∀ {Y T : ℝ}, 1≤Y → 2≤T → T≤Y^(3/8:ℝ) → ∀ j ∈ range 721,
      ∀ s : Finset Vx.V1o, (∀ c ∈ s, |c.val.1.im|≤T) →
      (∑ c ∈ s,spectralBin Y c.val.1.re j) ≤ C*Y^(15/16:ℝ)*(Real.log Y)^13 := by
  obtain ⟨C,hC,H⟩ := Vm0.V1qx
  refine ⟨C,hC,?_⟩
  intro Y T hy ht hty j hj s hs
  have hp : 0<Y := by linarith
  have hT : 0<T := by linarith
  obtain ⟨hlo,hhi⟩ := grid_bounds hj
  let σ := grid j
  let F := s.filter fun c => σ≤c.val.1.re
  have hc := H T σ ht hlo (by dsimp [σ]; linarith) F
    (fun c hc => (mem_filter.mp hc).2) (fun c hc => hs c (mem_filter.mp hc).1)
  have hLog : Real.log T≤Real.log Y := Real.log_le_log hT
    (hty.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hy (by norm_num : (3/8:ℝ)≤1)))
  have hcap : Y^(2*σ-1)*T^(4*(1-σ))≤Y^(15/16:ℝ) := calc
    _ ≤ Y^(2*σ-1)*(Y^(3/8:ℝ))^(4*(1-σ)) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hT.le hty (by dsimp [σ]; linarith)) (Real.rpow_nonneg hp.le _)
    _ = Y^((2*σ-1)+3/8*(4*(1-σ))) := by rw [← Real.rpow_mul hp.le,← Real.rpow_add hp]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hy (by dsimp [σ]; linarith)
  calc
    _ = Y^(2*σ-1)*(F.card:ℝ) := by
      simp only [spectralBin,← sum_filter,F,σ,sum_const,nsmul_eq_mul]; ring
    _ ≤ Y^(2*σ-1)*(C*T^(4*(1-σ))*(Real.log T)^13) := mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg hp.le _)
    _ = C*(Y^(2*σ-1)*T^(4*(1-σ)))*(Real.log T)^13 := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hcap hC.le)
      (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hLog 13)
      (by exact pow_nonneg (Real.log_nonneg (by linarith)) _) (by positivity)

theorem zeta_middle :
    ∃ C : ℝ, 0<C ∧ ∀ {Y : ℕ} {T r : ℝ}, 16≤Y → 2≤T → 0≤r → T≤(Y:ℝ)^(3/8:ℝ) →
      ∀ s : Finset Vx.V1o, (∀ c ∈ s, |c.val.1.im|≤T) →
      (∀ c ∈ s, 1/2≤c.val.1.re ∧ c.val.1.re≤7/8) →
      (∫ v in -r..r, ‖mellinSum s (fun j => j.val.1) Y v‖^2) ≤
        C*(Y:ℝ)^(901/960:ℝ)*(Real.log Y)^15 := by
  obtain ⟨C,hC,H⟩ := zeta_counted_grid
  let A := 33800/Real.log (14/13)
  have hA : 0<A := by dsimp [A]; positivity
  refine ⟨A*(721*C),by positivity,?_⟩
  intro Y T r hY hT hr hcap s ht hs
  have hy : 1≤(Y:ℝ) := by exact_mod_cast (show 1≤Y by omega)
  have hp : 0<(Y:ℝ) := by linarith
  have hw : (∑ c ∈ s,(Y:ℝ)^(2*c.val.1.re-1))≤
      (721*C)*(Y:ℝ)^(901/960:ℝ)*(Real.log Y)^13 := calc
    _ ≤ ∑ c ∈ s,(Y:ℝ)^(1/960:ℝ)*∑ j ∈ range 721,spectralBin Y c.val.1.re j :=
      sum_le_sum fun c hc => grid_dominate hy (hs c hc).1 (hs c hc).2
    _ = (Y:ℝ)^(1/960:ℝ)*∑ j ∈ range 721,∑ c ∈ s,spectralBin Y c.val.1.re j := by rw [← mul_sum,Finset.sum_comm]
    _ ≤ (Y:ℝ)^(1/960:ℝ)*∑ _j ∈ range 721,(C*(Y:ℝ)^(15/16:ℝ)*(Real.log Y)^13) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => H hy hT hcap j hj s ht) (by positivity)
    _ = _ := by
      simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
      rw [show (901/960:ℝ)=1/960+15/16 by norm_num,Real.rpow_add hp]; ring
  have hLog : Real.log T ≤ Real.log Y := Real.log_le_log (by linarith)
    (hcap.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hy (by norm_num : (3/8:ℝ)≤1)))
  apply (zeta_band hY hT hr s ht (fun c hc => (hs c hc).1)).trans
  calc
    _ ≤ (A*(Real.log Y)^2)*((721*C)*(Y:ℝ)^(901/960:ℝ)*(Real.log Y)^13) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hLog 2) hA.le)
        hw (sum_nonneg fun _ _ => Real.rpow_nonneg hp.le _) (by positivity)
    _ = _ := by ring

theorem derivative_budget {X B v : ℝ} (hx : 1≤X) (hL : Real.log X≤X^(1/4:ℝ))
    (hB : 1≤B) (hB' : B≤X^(11/30:ℝ)) (hv : X*|v|≤B) :
    (1+Real.log X)*(X⁻¹+2*Real.pi*|v|)^2*(X-1) ≤ 2*(1+2*Real.pi)^2 := by
  have hp : 0<X := by linarith
  have hlog : 0≤Real.log X := Real.log_nonneg hx
  have h1 : 1≤X^(1/4:ℝ) := Real.one_le_rpow hx (by norm_num)
  have h₂ : B^2≤X^(3/4:ℝ) := calc
    _ ≤ (X^(3/8:ℝ))^2 := pow_le_pow_left₀ (by linarith)
      (hB'.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))) 2
    _ = _ := by rw [← Real.rpow_natCast (X^(3/8:ℝ)) 2,← Real.rpow_mul hp.le]; norm_num
  have hprod : (1+Real.log X)*B^2≤2*X := calc
    _ ≤ (2*X^(1/4:ℝ))*X^(3/4:ℝ) :=
      mul_le_mul (by linarith) h₂ (sq_nonneg _) (by positivity)
    _ = _ := by rw [mul_assoc,← Real.rpow_add hp]; norm_num
  let W := 1+2*Real.pi
  have hw : 0<W := by dsimp [W]; positivity
  have hF : X⁻¹+2*Real.pi*|v|≤W*B/X := by
    apply (le_div_iff₀ hp).2
    rw [add_mul,inv_mul_cancel₀ hp.ne']
    dsimp [W]
    linarith [mul_le_mul_of_nonneg_left hv (by positivity : 0≤2*Real.pi)]
  calc
    _ ≤ (1+Real.log X)*(W*B/X)^2*X := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hF 2) (by positivity))
        (by linarith) (by linarith) (by positivity)
    _ = (((1+Real.log X)*B^2)/X)*W^2 := by field_simp
    _ ≤ 2*W^2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).2 hprod) (sq_nonneg _)

theorem packet_budget {X B v M L K : ℝ} (hx : 1≤X) (hL : Real.log X≤X^(1/4:ℝ))
    (hB : 1≤B) (hB' : B≤X^(11/30:ℝ)) (hv : X*|v|≤B) (hM : 0≤M) (hK : 0≤K)
    (h : L≤K*Real.sqrt X*(1+Real.log X)) :
    L*(M*(X⁻¹+2*Real.pi*|v|)^2)*(X-1) ≤ (K*M*(2*(1+2*Real.pi)^2))*Real.sqrt X := by
  have hscale := derivative_budget hx hL hB hB' hv
  calc
    _ ≤ (K*Real.sqrt X*(1+Real.log X))*(M*(X⁻¹+2*Real.pi*|v|)^2)*(X-1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by linarith)
    _ = (K*M*Real.sqrt X)*((1+Real.log X)*(X⁻¹+2*Real.pi*|v|)^2*(X-1)) := by ring
    _ ≤ (K*M*Real.sqrt X)*(2*(1+2*Real.pi)^2) := mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = _ := by ring

theorem cutoff_bounds {Y : ℕ} (hY : 16≤Y) :
    2≤rieszCut Y ∧ 1≤Real.sqrt Y ∧ 0≤Real.log (Y:ℝ) := by
  have hx : 16≤(Y:ℝ) := by exact_mod_cast hY
  have h₁ : 1≤(Y:ℝ) := by linarith
  refine ⟨?_,by exact (Real.one_le_sqrt).2 h₁,Real.log_nonneg h₁⟩
  change 2≤(Y:ℝ)^4
  exact (by linarith : 2≤(Y:ℝ)).trans (le_self_pow₀ h₁ (by decide))

theorem riesz_tail_budget {X q a : ℝ} (hx : 2≤X) (hq : 1≤q) (hqX : q≤X) (ha : 0≤a) :
    a*X^2*Real.log (q*(X^4+2))/X^4 ≤ 6*a := by
  have hp : 0<X := by linarith
  calc
    _ ≤ a*X^2*(6*X)/X^4 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (tail_log hx hq hqX) (by positivity)) (by positivity)
    _ = (6*a)/X := by field_simp
    _ ≤ _ := div_le_self (by positivity) (by linarith)

theorem norm_add_short {a b c : ℂ} {A B : ℝ} (hab : ‖a+b‖≤A) (hbc : ‖b-c‖≤B) :
    ‖a+c‖≤A+B := by
  have he : a+c=(a+b)-(b-c) := by ring
  rw [he]; exact (norm_sub_le _ _).trans (add_le_add hab hbc)

theorem truncation_cost {Y : ℕ} (hY : 16≤Y) {C : ℝ} (hC : 0≤C) :
    C/(Y:ℝ)^2 ≤ C*Real.sqrt Y := by
  have hy : 1≤(Y:ℝ) := by exact_mod_cast (show 1≤Y by omega)
  exact (div_le_self hC (one_le_pow₀ hy)).trans (le_mul_of_one_le_right hC (cutoff_bounds hY).2.1)

theorem character_on_arc : ∃ C : ℝ, 0<C ∧ ∀ᶠ Y : ℕ in atTop, ∀ {B v : ℝ}, 1≤B →
    B≤(Y:ℝ)^(11/30:ℝ) → (Y:ℝ)*|v|≤B → ∀ χ : PrimitiveComplexCharacter, χ.modulus≤Y →
    ‖vmTwist Y (fun k => weight ((k:ℝ)/Y)) v χ.character +
      mellinSum ((V1 χ).V14 (highCut Y B)) (V1 χ).zeros Y v‖ ≤ C*Real.sqrt Y := by
  obtain ⟨E,M,hE,hM,HE⟩ := character_mellin
  obtain ⟨K,hK,HK⟩ := truncate_character
  let a : ℝ := 1024/Real.log (14/13)
  let D := (E+6*a)*M*(2*(1+2*Real.pi)^2)
  have ha : 0<a := by dsimp [a]; positivity
  have hD : 0<D := by dsimp [D]; positivity
  refine ⟨D+8+K,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (16:ℕ),GoldbachGRHBudget.eventually_log_pow_le 1 (1/4) 1
    (by norm_num) (by norm_num)] with Y hY hL
  rw [one_mul,pow_one] at hL
  intro B v hB hB' hv χ hχ
  obtain ⟨hU,hroot,hlog⟩ := cutoff_bounds hY
  have hx : 16≤(Y:ℝ) := by exact_mod_cast hY
  have hq : 1≤(χ.modulus:ℝ) := by exact_mod_cast χ.positive
  have hqY : (χ.modulus:ℝ)≤Y := by exact_mod_cast hχ
  have hpp := HE hY v _ hU χ
  have hsmall := HK hY hB hB' hv χ hχ
  have hcap : E*Real.sqrt Y*(1+Real.log χ.modulus)+a*(Y:ℝ)^2*Real.log ((χ.modulus:ℝ)*(rieszCut Y+2))/rieszCut Y ≤
      (E+6*a)*Real.sqrt Y*(1+Real.log Y) := by
    have h₁ := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) (Real.log_le_log (by linarith : 0<(χ.modulus:ℝ)) hqY))
      (by positivity : 0≤E*Real.sqrt Y)
    have h₂ := riesz_tail_budget (by linarith : 2≤(Y:ℝ)) hq hqY ha.le
    have hh : 6*a ≤ 6*a*(Real.sqrt Y*(1+Real.log Y)) := le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le hroot (by linarith))
    exact (add_le_add h₁ (h₂.trans hh)).trans_eq (by ring)
  have he := packet_budget (by linarith : 1≤(Y:ℝ)) hL hB hB' hv (by linarith : 0≤M) (by positivity) hcap
  have hg := norm_add_short hpp hsmall
  apply hg.trans
  change _ ≤ (D+8+K)*Real.sqrt Y
  have h8 : 8≤8*Real.sqrt Y := le_mul_of_one_le_right (by norm_num) hroot
  have hb := add_le_add (add_le_add he h8) (truncation_cost hY hK.le)
  exact hb.trans_eq (by dsimp [D]; ring)

theorem zeta_on_arc : ∃ C : ℝ, 0<C ∧ ∀ᶠ Y : ℕ in atTop, ∀ {B v : ℝ}, 1≤B →
    B≤(Y:ℝ)^(11/30:ℝ) → (Y:ℝ)*|v|≤B →
    ‖vmTwist Y (fun k => weight ((k:ℝ)/Y)) v (1 : DirichletCharacter ℂ 1) +
      mellinSum (Vx.V3b (highCut Y B)) (fun j => j.val.1) Y v‖ ≤ C*Real.sqrt Y := by
  obtain ⟨E,M,hE,hM,HE⟩ := principal_mellin
  obtain ⟨K,hK,HK⟩ := truncate_zeta
  let a : ℝ := 2496/Real.log (14/13)
  let D := (E+6*a+1)*M*(2*(1+2*Real.pi)^2)
  have ha : 0<a := by dsimp [a]; positivity
  have hD : 0<D := by dsimp [D]; positivity
  refine ⟨D+K,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (16:ℕ),GoldbachGRHBudget.eventually_log_pow_le 1 (1/4) 1
    (by norm_num) (by norm_num)] with Y hY hL
  rw [one_mul,pow_one] at hL
  intro B v hB hB' hv
  obtain ⟨hU,hroot,hlog⟩ := cutoff_bounds hY
  have hx : 16≤(Y:ℝ) := by exact_mod_cast hY
  have hpp := HE hY v _ hU
  have hsmall := HK hY hB hB' hv
  have hcap : E*Real.sqrt Y+a*(Y:ℝ)^2*Real.log (rieszCut Y+2)/rieszCut Y+1/8 ≤
      (E+6*a+1)*Real.sqrt Y*(1+Real.log Y) := by
    have h₂ := riesz_tail_budget (by linarith : 2≤(Y:ℝ)) (le_refl (1:ℝ)) (by linarith) ha.le
    rw [one_mul] at h₂
    have hh : 6*a+1 ≤ (6*a+1)*Real.sqrt Y := le_mul_of_one_le_right (by positivity) hroot
    apply le_trans _ (le_mul_of_one_le_right (by positivity : 0≤(E+6*a+1)*Real.sqrt Y) (by linarith : 1≤1+Real.log Y))
    change E*Real.sqrt Y+a*(Y:ℝ)^2*Real.log ((Y:ℝ)^4+2)/(Y:ℝ)^4+1/8≤_
    linarith
  have he := packet_budget (by linarith : 1≤(Y:ℝ)) hL hB hB' hv (by linarith : 0≤M) (by positivity) hcap
  apply (norm_add_short hpp hsmall).trans
  exact (add_le_add he (truncation_cost hY hK.le)).trans_eq (by dsimp [D]; ring)

noncomputable def admissible (q : ℕ) := (primitiveCharacters q).filter (· ≠ 1)

def pack (q : ℕ) (hq : 0<q) : {χ // χ ∈ admissible q} ↪ PrimitiveComplexCharacter where
  toFun χ :=
    let hp := mem_filter.mp χ.property
    ⟨q,hq,χ.val,(mem_filter.mp hp.1).2,hp.2⟩
  inj' := by
    intro a b H
    have f := congrArg (fun c : PrimitiveComplexCharacter => (⟨c.modulus,c.character⟩ : Σ q,DirichletCharacter ℂ q)) H
    have g : (⟨q,a.val⟩ : Σ q,DirichletCharacter ℂ q)=⟨q,b.val⟩ := f
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj g).2)

noncomputable def familyAt (q : ℕ) : Finset PrimitiveComplexCharacter :=
  if h : 0<q then (admissible q).attach.map (pack q h) else ∅

theorem family_level {q : ℕ} {c : PrimitiveComplexCharacter} (hc : c ∈ familyAt q) : c.modulus=q := by
  unfold familyAt at hc
  split_ifs at hc with h
  · obtain ⟨a,_,rfl⟩ := mem_map.mp hc; rfl
  · simp at hc

theorem family_card (q : ℕ) : (familyAt q).card≤q := by
  rw [familyAt]
  split_ifs with h
  · rw [card_map,card_attach]
    let : NeZero q := ⟨h.ne'⟩
    exact (card_le_univ _).trans (calc
      Fintype.card (DirichletCharacter ℂ q) = q.totient := by
        rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
      _ ≤ _ := Nat.totient_le _)
  · simp

noncomputable def families (s : Finset ℕ) : Finset PrimitiveComplexCharacter := s.biUnion familyAt

theorem families_sum (s : Finset ℕ) {M : Type*} [AddCommMonoid M] (f : PrimitiveComplexCharacter → M) :
    ∑ c ∈ families s,f c = ∑ q ∈ s,∑ c ∈ familyAt q,f c := by
  apply sum_biUnion
  intro q _ r _ hqr
  exact disjoint_left.mpr fun c hc hd => hqr ((family_level hc).symm.trans (family_level hd))

theorem families_modulus {s : Finset ℕ} {c : PrimitiveComplexCharacter} (hc : c ∈ families s) : c.modulus ∈ s := by
  obtain ⟨q,hq,h⟩ := mem_biUnion.mp hc
  rwa [family_level h]

noncomputable def twistEnergy {q : ℕ} (Y : ℕ) (χ : DirichletCharacter ℂ q) : ℝ :=
  ∫ v in -(wideRadius Y q)..wideRadius Y q, ‖vmTwist Y (fun k => weight ((k:ℝ)/Y)) v χ‖^2
noncomputable def charEnergy (Y : ℕ) (χ : PrimitiveComplexCharacter) := twistEnergy Y χ.character
noncomputable def zetaEnergy (Y : ℕ) := twistEnergy Y (1 : DirichletCharacter ℂ 1)

theorem charEnergy_nonneg (Y : ℕ) (χ : PrimitiveComplexCharacter) : 0≤charEnergy Y χ := by
  apply intervalIntegral.integral_nonneg
  · have : 0≤wideRadius Y χ.modulus := by unfold wideRadius; positivity
    linarith
  · exact fun _ _ => sq_nonneg _

theorem level_account {q : ℕ} (hq : 0<q) (Y : ℕ) :
    ∑ χ ∈ primitiveCharacters q,twistEnergy Y χ =
      (∑ χ ∈ familyAt q,charEnergy Y χ)+(if q=1 then zetaEnergy Y else 0) := by
  have hpack : (∑ χ ∈ familyAt q,charEnergy Y χ) = ∑ χ ∈ admissible q,twistEnergy Y χ := by
    rw [familyAt,dite_eq_left hq,sum_map]
    exact sum_attach (admissible q) (twistEnergy Y)
  have hone : (1:DirichletCharacter ℂ q) ∈ primitiveCharacters q ↔ q=1 := by
    let : NeZero q := ⟨hq.ne'⟩
    simp [primitiveCharacters,DirichletCharacter.IsPrimitive,DirichletCharacter.conductor_one,eq_comm]
  rw [hpack]
  calc
    _ = (∑ χ ∈ admissible q,twistEnergy Y χ)+
        ∑ χ ∈ (primitiveCharacters q).filter (fun χ => ¬χ≠1),twistEnergy Y χ :=
      (sum_filter_add_sum_filter_not _ _ _).symm
    _ = _ := by
      congr 1
      simp only [not_not,sum_filter]
      by_cases hq₁ : q=1
      · subst q
        rw [sum_eq_single (1:DirichletCharacter ℂ 1)]
        · simp [zetaEnergy]
        · intro b _ hb; simp [hb]
        · intro hn; exact (hn (hone.mpr rfl)).elim
      · simp [hq₁,hone]

theorem vm_account {Y : ℕ} (hY : 1≤Y) :
    vmMass Y weight = zetaEnergy Y +
      ∑ χ ∈ families (Icc 1 ⌊(Y:ℝ)^(11/30:ℝ)⌋₊),charEnergy Y χ := by
  let P := ⌊(Y:ℝ)^(11/30:ℝ)⌋₊
  have hp : 1≤P := Nat.le_floor (Real.one_le_rpow (by exact_mod_cast hY) (by norm_num))
  have hrow (q : ℕ) (hq : q ∈ Icc 1 P) :
      (∫ v in -(wideRadius Y q)..wideRadius Y q, vmDensity q Y (fun k => weight ((k:ℝ)/Y)) v) =
      (∑ c ∈ familyAt q,charEnergy Y c)+(if q=1 then zetaEnergy Y else 0) := by
    rw [← level_account (mem_Icc.mp hq).1 Y]
    unfold vmDensity twistEnergy
    apply intervalIntegral.integral_finsetSum
    intro χ _
    apply Continuous.intervalIntegrable
    unfold vmTwist GoldbachFourthMoment.phase; fun_prop
  unfold vmMass
  rw [families_sum,sum_congr rfl hrow,sum_add_distrib,add_comm]
  simp [P,hp]

noncomputable def lower {ι : Type} (s : Finset ι) (ρ : ι → ℂ) := s.filter fun i => (ρ i).re<1/2
noncomputable def upper {ι : Type} (s : Finset ι) (ρ : ι → ℂ) := s.filter fun i => ¬(ρ i).re<1/2
noncomputable def central {ι : Type} (s : Finset ι) (ρ : ι → ℂ) :=
  (upper s ρ).filter fun i => (ρ i).re≤7/8
noncomputable def farRight {ι : Type} (s : Finset ι) (ρ : ι → ℂ) :=
  (upper s ρ).filter fun i => ¬(ρ i).re≤7/8

theorem central_strip {ι : Type} {s : Finset ι} {ρ : ι → ℂ} {i : ι} (hi : i ∈ central s ρ) :
    i ∈ s ∧ 1/2≤(ρ i).re ∧ (ρ i).re≤7/8 :=
  ⟨(mem_filter.mp (mem_filter.mp hi).1).1,le_of_not_gt (mem_filter.mp (mem_filter.mp hi).1).2,(mem_filter.mp hi).2⟩

theorem mellin_partition {ι : Type} (s : Finset ι) (ρ : ι → ℂ) {Y : ℕ} (hY : 1≤Y) (v : ℝ) :
    mellinSum s ρ Y v = mellinSum (lower s ρ) ρ Y v +
      (mellinSum (central s ρ) ρ Y v + mellinSum (farRight s ρ) ρ Y v) := by
  simp only [mellin_as_sum _ _ hY,lower,central,farRight,sum_filter_add_sum_filter_not,upper]

noncomputable def arcEnergy (f : ℝ → ℂ) (r : ℝ) := ∫ v in -r..r, ‖f v‖^2
noncomputable def zeroEnergy {ι : Type} (s : Finset ι) (ρ : ι → ℂ) (Y : ℕ) (r : ℝ) :=
  arcEnergy (mellinSum s ρ Y) r

theorem mellin_cont {ι : Type} (s : Finset ι) (ρ : ι → ℂ) {Y : ℕ} (hY : 16≤Y) :
    Continuous (mellinSum s ρ Y) := by
  have h : mellinSum s ρ Y = fun v => (𝓕 (schwartz s ρ (by omega : 1≤Y))) (-v) :=
    funext (fourier_identity s ρ hY)
  rw [h]; exact (SchwartzMap.continuous _).comp continuous_neg

theorem four_terms {a b c e : ℂ} {K : ℝ} (h : ‖a+(b+(c+e))‖≤K) :
    ‖a‖^2 ≤ 4*(K^2+‖b‖^2+‖c‖^2+‖e‖^2) := by
  have hsum : ‖a‖≤K+(‖b‖+(‖c‖+‖e‖)) := calc
    _ = ‖(a+(b+(c+e)))-(b+(c+e))‖ := by rw [add_sub_cancel_right]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h
      ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))))
  apply (pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans
  nlinarith only [sq_nonneg (K-‖b‖),sq_nonneg (K-‖c‖),sq_nonneg (K-‖e‖),
    sq_nonneg (‖b‖-‖c‖),sq_nonneg (‖b‖-‖e‖),sq_nonneg (‖c‖-‖e‖)]

theorem split_arc {ι : Type} (s : Finset ι) (ρ : ι → ℂ) {Y : ℕ} (hY : 16≤Y) {r K : ℝ}
    (hr : 0≤r) (g : ℝ → ℂ) (hg : Continuous g)
    (h : ∀ v ∈ Set.Icc (-r) r, ‖g v+mellinSum s ρ Y v‖≤K) :
    arcEnergy g r ≤ 4*(2*r*K^2+zeroEnergy (lower s ρ) ρ Y r+
      zeroEnergy (central s ρ) ρ Y r+zeroEnergy (farRight s ρ) ρ Y r) := by
  let A (u : Finset ι) (v : ℝ) := ‖mellinSum u ρ Y v‖^2
  have hi (u : Finset ι) : IntervalIntegrable (A u) volume (-r) r :=
    ((mellin_cont u ρ hY).norm.pow 2).intervalIntegrable _ _
  have h0 : IntervalIntegrable (fun _ : ℝ => K^2) volume (-r) r := intervalIntegrable_const
  let L := lower s ρ
  let M := central s ρ
  let R := farRight s ρ
  have F (v : ℝ) (hv : v ∈ Set.Icc (-r) r) :
      ‖g v‖^2 ≤ 4*(K^2+A L v+A M v+A R v) := by
    apply four_terms; rw [← mellin_partition _ _ (by omega : 1≤Y)]; exact h v hv
  apply (intervalIntegral.integral_mono_on (by linarith : -r≤r)
    ((hg.norm.pow 2).intervalIntegrable _ _) ((((h0.add (hi L)).add (hi M)).add (hi R)).const_mul 4) F).trans_eq
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add ((h0.add (hi L)).add (hi M)) (hi R),
    intervalIntegral.integral_add (h0.add (hi L)) (hi M),intervalIntegral.integral_add h0 (hi L),
    intervalIntegral.integral_const,smul_eq_mul]
  rw [show r- -r=2*r by ring]; rfl

noncomputable def compareP (Y : ℕ) := (Y:ℝ)^(11/30:ℝ)
noncomputable def ratio (Y q : ℕ) := compareP Y/(q:ℝ)
noncomputable def effectiveHeight (Y q : ℕ) := highCut Y (ratio Y q)
noncomputable def charSet (Y : ℕ) (χ : PrimitiveComplexCharacter) :=
  (V1 χ).V14 (effectiveHeight Y χ.modulus)
noncomputable def zetaSet (Y : ℕ) := Vx.V3b (effectiveHeight Y 1)

theorem radius_as_ratio (Y q : ℕ) : wideRadius Y q=ratio Y q/Y := by
  unfold wideRadius ratio compareP; ring

theorem ratio_bounds {Y q : ℕ} (hq : 1≤q) (hqP : (q:ℝ)≤compareP Y) :
    1≤ratio Y q ∧ ratio Y q≤compareP Y := by
  have hp : 1≤(q:ℝ) := by exact_mod_cast hq
  exact ⟨(one_le_div (by linarith)).2 hqP,div_le_self (by unfold compareP; positivity) hp⟩

theorem ratio_frequency {Y q : ℕ} (hY : 1≤Y) {v : ℝ} (hv : v ∈ Set.Icc (-(wideRadius Y q)) (wideRadius Y q)) :
    (Y:ℝ)*|v|≤ratio Y q := by
  have hp : 0<(Y:ℝ) := by exact_mod_cast hY
  have h := abs_le.mpr hv
  rw [radius_as_ratio] at h
  exact (mul_comm _ _).trans_le ((le_div_iff₀ hp).mp h)

theorem char_split : ∃ C : ℝ, 0<C ∧ ∀ᶠ Y : ℕ in atTop,
    ∀ χ : PrimitiveComplexCharacter, (χ.modulus:ℝ)≤compareP Y →
    let s := charSet Y χ; let ρ := (V1 χ).zeros; let r := wideRadius Y χ.modulus
    charEnergy Y χ ≤ 4*(2*r*(C^2*Y)+zeroEnergy (lower s ρ) ρ Y r+
      zeroEnergy (central s ρ) ρ Y r+zeroEnergy (farRight s ρ) ρ Y r) := by
  obtain ⟨C,hC,H⟩ := character_on_arc
  refine ⟨C,hC,?_⟩
  filter_upwards [H,eventually_ge_atTop (16:ℕ)] with Y hh hY
  intro χ hq
  dsimp only
  have hy : 1≤(Y:ℝ) := by exact_mod_cast (show 1≤Y by omega)
  have hqY : χ.modulus≤Y := by
    have hp : compareP Y≤(Y:ℝ) := by simpa only [compareP,Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hy (by norm_num : (11/30:ℝ)≤1)
    exact_mod_cast hq.trans hp
  obtain ⟨hB,hB'⟩ := ratio_bounds χ.positive hq
  have hv := split_arc (charSet Y χ) (V1 χ).zeros hY
    (show 0≤wideRadius Y χ.modulus by unfold wideRadius; positivity)
    (fun v => vmTwist Y (fun k => weight ((k:ℝ)/Y)) v χ.character)
    (by unfold vmTwist GoldbachFourthMoment.phase; fun_prop)
    (fun v hv => hh hB hB' (ratio_frequency (by omega : 1≤Y) hv) χ hqY)
  simpa only [charEnergy,twistEnergy,arcEnergy,mul_pow,Real.sq_sqrt (Nat.cast_nonneg Y)] using hv

theorem zeta_split : ∃ C : ℝ, 0<C ∧ ∀ᶠ Y : ℕ in atTop,
    let s := zetaSet Y; let ρ := fun c : Vx.V1o => c.val.1; let r := wideRadius Y 1
    zetaEnergy Y ≤ 4*(2*r*(C^2*Y)+zeroEnergy (lower s ρ) ρ Y r+
      zeroEnergy (central s ρ) ρ Y r+zeroEnergy (farRight s ρ) ρ Y r) := by
  obtain ⟨C,hC,H⟩ := zeta_on_arc
  refine ⟨C,hC,?_⟩
  filter_upwards [H,eventually_ge_atTop (16:ℕ)] with Y hh hY
  dsimp only
  have hy : 1≤(Y:ℝ) := by exact_mod_cast (show 1≤Y by omega)
  have hq : ((1:ℕ):ℝ)≤compareP Y := by simpa [compareP] using Real.one_le_rpow hy (by norm_num : (0:ℝ)≤11/30)
  obtain ⟨hB,hB'⟩ := ratio_bounds (le_refl 1) hq
  have hv := split_arc (zetaSet Y) (fun c => c.val.1) hY
    (show 0≤wideRadius Y 1 by unfold wideRadius; positivity)
    (fun v => vmTwist Y (fun k => weight ((k:ℝ)/Y)) v (1 : DirichletCharacter ℂ 1))
    (by unfold vmTwist GoldbachFourthMoment.phase; fun_prop)
    (fun v hv => hh hB hB' (ratio_frequency (by omega : 1≤Y) hv))
  simpa only [zetaEnergy,twistEnergy,arcEnergy,mul_pow,Real.sq_sqrt (Nat.cast_nonneg Y)] using hv

noncomputable def levels (Y : ℕ) := Icc 1 ⌊compareP Y⌋₊
noncomputable def conductorBlock (Y j : ℕ) := families ((levels Y).filter fun q => Nat.log 2 q = j)

theorem sum_blocks {M : Type*} [AddCommMonoid M] (Y : ℕ) (f : PrimitiveComplexCharacter → M) :
    ∑ j ∈ range (count ⌊compareP Y⌋₊),∑ χ ∈ conductorBlock Y j,f χ =
      ∑ χ ∈ families (levels Y),f χ := by
  simp only [conductorBlock,families_sum]
  apply sum_fiberwise_of_maps_to
  intro q hq
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp hq).2))

theorem block_bounds {Y j : ℕ} {χ : PrimitiveComplexCharacter} (h : χ ∈ conductorBlock Y j) :
    (χ.modulus:ℝ)≤compareP Y ∧ 2^j≤χ.modulus ∧ χ.modulus<2*2^j := by
  obtain ⟨hq,hj⟩ := mem_filter.mp (families_modulus h)
  have hq' := (mem_Icc.mp hq).2
  have hp : 0≤compareP Y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨(by exact_mod_cast hq' : (χ.modulus:ℝ)≤(⌊compareP Y⌋₊:ℝ)).trans (Nat.floor_le hp),?_⟩
  rw [← hj]
  refine ⟨Nat.pow_log_le_self 2 χ.positive.ne',?_⟩
  simpa [pow_succ,mul_comm] using (Nat.lt_pow_succ_log_self (by norm_num : 1<2) χ.modulus)

theorem block_card (Y j : ℕ) :
    (conductorBlock Y j).card≤(2*2^j)^2 := by
  let R := 2^j
  let S := (levels Y).filter fun q => Nat.log 2 q=j
  have hsub : S⊆range (2*R) := by
    intro q hq
    obtain ⟨_,he⟩ := mem_filter.mp hq
    apply mem_range.mpr
    dsimp [R]; rw [← he]
    simpa [pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by norm_num : 1<2) q
  calc
    _ = ∑ χ ∈ families S,(1:ℕ) := by simp [S,conductorBlock]
    _ = ∑ q ∈ S,(familyAt q).card := by rw [families_sum]; simp
    _ ≤ ∑ _q ∈ S,2*R := sum_le_sum fun q h => (family_card _).trans (mem_range.mp (hsub h)).le
    _ ≤ ∑ _q ∈ range (2*R),2*R := sum_le_sum_of_subset_of_nonneg hsub (by intros; omega)
    _ = _ := by simp [R,pow_two]

noncomputable def blockT (Y j : ℕ) := 2*(Y:ℝ)^(1/480:ℝ)*compareP Y/((2:ℝ)^j)

theorem level_height {Y q : ℕ} (hq : 1≤q) :
    effectiveHeight Y q≤(Y:ℝ)^(177/480:ℝ) := by
  have hqr : 1≤(q:ℝ) := by exact_mod_cast hq
  calc
    _ ≤ (Y:ℝ)^(1/480:ℝ)*compareP Y := mul_le_mul_of_nonneg_left
      (div_le_self (by unfold compareP; positivity) hqr) (by positivity)
    _ = _ := by
      unfold compareP
      by_cases h : Y=0
      · subst Y; norm_num
      · rw [← Real.rpow_add (by exact_mod_cast (Nat.pos_of_ne_zero h) : 0<(Y:ℝ))]; norm_num

theorem block_budget :
    ∀ᶠ Y : ℕ in atTop, ∀ j ∈ range (count ⌊compareP Y⌋₊),
    2≤blockT Y j ∧ ((2*2^j:ℕ):ℝ)^2*blockT Y j ≤ (Y:ℝ)^(59/80:ℝ) ∧
    (2:ℝ)^j*blockT Y j≤2*(Y:ℝ)^(3/8:ℝ) ∧
    ∀ χ ∈ conductorBlock Y j, effectiveHeight Y χ.modulus≤blockT Y j := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/480)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [height_budget,ht.eventually (eventually_ge_atTop (2:ℝ)),eventually_ge_atTop (16:ℕ)] with Y hHd hL hY
  change 2≤(Y:ℝ)^(1/480:ℝ) at hL
  have hy : 1≤(Y:ℝ) := by exact_mod_cast (show 1≤Y by omega)
  have hpos : 0<(Y:ℝ) := by linarith
  have hP : 1≤compareP Y := Real.one_le_rpow hy (by norm_num)
  have hf : 1≤⌊compareP Y⌋₊ := Nat.le_floor (by simpa using hP)
  intro j hj
  let R : ℝ := 2^j
  have hR : 0<R := by dsimp [R]; positivity
  have hR1 : 1≤R := one_le_pow₀ (by norm_num)
  have hRN : 2^j ≤ ⌊compareP Y⌋₊ := (Nat.pow_le_pow_right (by norm_num : 0<2)
    (Nat.le_of_lt_succ (mem_range.mp hj))).trans (Nat.pow_log_le_self 2 (by omega))
  have hRP : R≤compareP Y := (by dsimp [R]; exact_mod_cast hRN : R≤(⌊compareP Y⌋₊:ℝ)).trans
    (Nat.floor_le (by linarith only [hP]))
  have hprod : R*blockT Y j=2*((Y:ℝ)^(1/480:ℝ)*compareP Y) := by
    change R*(2*(Y:ℝ)^(1/480:ℝ)*compareP Y/R)=_; field_simp
  have hPpow : (Y:ℝ)^(1/480:ℝ)*compareP Y≤(Y:ℝ)^(3/8:ℝ) := by
    unfold compareP; rw [← Real.rpow_add hpos]; exact Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
  refine ⟨?_,?_,?_,?_⟩
  · change 2≤2*(Y:ℝ)^(1/480:ℝ)*compareP Y/R
    rw [le_div_iff₀ hR]
    nlinarith [mul_le_mul_of_nonneg_right (by linarith only [hL] : 1≤(Y:ℝ)^(1/480:ℝ)) (by linarith : 0≤compareP Y)]
  · simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,blockT,compareP,R] using hHd R hR hRP
  · change R*blockT Y j≤_; rw [hprod]; linarith
  · intro χ hχ
    have hqr : R≤(χ.modulus:ℝ) := by dsimp [R]; exact_mod_cast (block_bounds hχ).2.1
    have hq : 0<(χ.modulus:ℝ) := by exact_mod_cast χ.positive
    change (Y:ℝ)^(1/480:ℝ)*(compareP Y/χ.modulus) ≤ 2*(Y:ℝ)^(1/480:ℝ)*compareP Y/R
    rw [← mul_div_assoc]
    have h0 : 0≤(Y:ℝ)^(1/480:ℝ)*compareP Y := by positivity
    exact (div_le_div_of_nonneg_left h0 hR hqr).trans (div_le_div_of_nonneg_right (by linarith only [h0]) hR.le)

noncomputable def centralCost (Y : ℕ) (χ : PrimitiveComplexCharacter) :=
  zeroEnergy (central (charSet Y χ) (V1 χ).zeros) (V1 χ).zeros Y (wideRadius Y χ.modulus)
noncomputable def leftCost (Y : ℕ) (χ : PrimitiveComplexCharacter) :=
  zeroEnergy (lower (charSet Y χ) (V1 χ).zeros) (V1 χ).zeros Y (wideRadius Y χ.modulus)
noncomputable def rightCost (Y : ℕ) (χ : PrimitiveComplexCharacter) :=
  zeroEnergy (farRight (charSet Y χ) (V1 χ).zeros) (V1 χ).zeros Y (wideRadius Y χ.modulus)

theorem block_central :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ Y : ℕ in atTop, ∀ j ∈ range (count ⌊compareP Y⌋₊),
    (∑ χ ∈ conductorBlock Y j,centralCost Y χ) ≤ C*(Y:ℝ)^(319/320:ℝ)*(Real.log Y)^15 := by
  obtain ⟨C,hC,H⟩ := middle_family
  refine ⟨C,hC,?_⟩
  filter_upwards [block_budget,eventually_ge_atTop (16:ℕ)] with Y hB hY
  intro j hj
  obtain ⟨hT,hQT,_,hc⟩ := hB j hj
  apply H hY (Q:=2*2^j) (by exact Nat.succ_le_of_lt (by positivity : 0<2*2^j)) hT hQT (conductorBlock Y j) (fun χ hχ => (block_bounds hχ).2.2.le)
    (fun χ => central (charSet Y χ) (V1 χ).zeros) _ (fun _ _ _ hi => (central_strip hi).2)
    (fun χ => wideRadius Y χ.modulus) (fun _ _ => by unfold wideRadius; positivity)
  intro χ hχ i hi
  exact ((V1 χ).V2r _ _).mpr ((((V1 χ).V2r _ _).mp (central_strip hi).1).trans (hc χ hχ))

theorem log_cap {X Q T q : ℝ} (hx : 2≤X) (hQ : 1≤Q) (hT : 2≤T) (hq : 1≤q) (hqQ : q≤Q)
    (hQT : Q^2*T≤X^(59/80:ℝ)) : Real.log (q*(T+2)) ≤ 2*Real.log X := by
  have hp : 0<X := by linarith
  have hT0 : 0≤T := by linarith
  have hq0 : 0<q := by linarith
  have h₁ : q*T≤X := calc
    _ ≤ Q^2*T := mul_le_mul_of_nonneg_right (hqQ.trans (le_self_pow₀ hQ (by decide : (2:ℕ)≠0))) hT0
    _ ≤ _ := hQT
    _ ≤ _ := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤X) (by norm_num : (59/80:ℝ)≤1)
  have hqT : q*(T+2)≤X^2 := calc
    _ ≤ q*(2*T) := mul_le_mul_of_nonneg_left (by linarith) hq0.le
    _ ≤ 2*X := by linarith only [h₁]
    _ ≤ _ := by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hx)]
  simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity : 0<q*(T+2)) hqT

theorem block_left :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ Y : ℕ in atTop, ∀ j ∈ range (count ⌊compareP Y⌋₊),
    (∑ χ ∈ conductorBlock Y j,leftCost Y χ) ≤ C*(Y:ℝ)^(3/4:ℝ)*(Real.log Y)^2 := by
  let D := 32/Real.log (14/13)
  have hD : 0<D := by dsimp [D]; positivity
  refine ⟨3072*D^2,by positivity,?_⟩
  filter_upwards [block_budget,eventually_ge_atTop (16:ℕ)] with Y hB hY
  intro j hj
  obtain ⟨hT,hQT,hRT,hHe⟩ := hB j hj
  let R := (2:ℝ)^j
  let T := blockT Y j
  let F := conductorBlock Y j
  have hR : 1≤R := one_le_pow₀ (by norm_num)
  have hTp : 0<T := by dsimp [T]; linarith
  have hy : 16≤(Y:ℝ) := by exact_mod_cast hY
  have hy0 : 0<(Y:ℝ) := by linarith
  have hlog : 0≤Real.log (Y:ℝ) := Real.log_nonneg (by linarith)
  have hQTr : (2*R)^2*T≤(Y:ℝ)^(59/80:ℝ) := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,R,T] using hQT
  have localBound (χ : PrimitiveComplexCharacter) (hχ : χ ∈ F) :
      leftCost Y χ ≤ 12*(4*D*T*Real.log Y)^2 := by
    let s := lower (charSet Y χ) (V1 χ).zeros
    have hs : s⊆(V1 χ).V14 T := by
      intro i hi
      exact ((V1 χ).V2r _ i).mpr ((((V1 χ).V2r _ i).mp (mem_filter.mp hi).1).trans (hHe χ hχ))
    have hl : Real.log ((χ.modulus:ℝ)*(T+2)) ≤ 2*Real.log Y := log_cap
      (by linarith) (by linarith : 1≤2*R) hT (by exact_mod_cast χ.positive)
      (by dsimp [R]; exact_mod_cast (block_bounds hχ).2.2.le) hQTr
    have hq1 : 1≤(χ.modulus:ℝ) := by exact_mod_cast χ.positive
    have hpos : 0≤Real.log ((χ.modulus:ℝ)*(T+2)) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 (by linarith))
    apply (character_left hY hT (show 0≤wideRadius Y χ.modulus by unfold wideRadius; positivity) χ s hs
      (fun i hi => (mem_filter.mp hi).2.le)).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀ (by change 0≤D*(T+1)*_; positivity)
    calc
      D*(T+1)*Real.log ((χ.modulus:ℝ)*(T+2)) ≤ D*(2*T)*(2*Real.log Y) := mul_le_mul
        (mul_le_mul_of_nonneg_left (by linarith) hD.le) hl hpos (by positivity)
      _ = _ := by ring
  have hcard : (F.card:ℝ)≤(2*R)^2 := by dsimp [F,R]; exact_mod_cast block_card Y j
  have hweight : (R*T)^2≤4*(Y:ℝ)^(3/4:ℝ) := calc
    _ ≤ (2*(Y:ℝ)^(3/8:ℝ))^2 := pow_le_pow_left₀ (by positivity) hRT 2
    _ = _ := by rw [mul_pow,← Real.rpow_natCast ((Y:ℝ)^(3/8:ℝ)) 2,← Real.rpow_mul hy0.le]; norm_num
  calc
    _ ≤ ∑ _χ ∈ F,12*(4*D*T*Real.log Y)^2 := sum_le_sum localBound
    _ = (F.card:ℝ)*(12*(4*D*T*Real.log Y)^2) := by simp
    _ ≤ (2*R)^2*(12*(4*D*T*Real.log Y)^2) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (768*D^2*(Real.log Y)^2)*(R*T)^2 := by ring
    _ ≤ (768*D^2*(Real.log Y)^2)*(4*(Y:ℝ)^(3/4:ℝ)) := mul_le_mul_of_nonneg_left hweight (by positivity)
    _ = _ := by ring

theorem block_noise {Y : ℕ} (hY : 16≤Y) (j : ℕ) (hj : j ∈ range (count ⌊compareP Y⌋₊)) (C : ℝ) :
    (∑ χ ∈ conductorBlock Y j,2*wideRadius Y χ.modulus*(C^2*Y)) ≤ 8*C^2*(Y:ℝ)^(3/4:ℝ) := by
  let R := (2:ℝ)^j
  let F := conductorBlock Y j
  have hR : 0<R := by dsimp [R]; positivity
  have hy : 1≤(Y:ℝ) := by exact_mod_cast (show 1≤Y by omega)
  have hp : 0<(Y:ℝ) := by linarith
  have hP : 1≤compareP Y := Real.one_le_rpow hy (by norm_num)
  have hf : 1≤⌊compareP Y⌋₊ := Nat.le_floor (by simpa using hP)
  have hRN : 2^j ≤ ⌊compareP Y⌋₊ := (Nat.pow_le_pow_right (by norm_num : 0<2)
    (Nat.le_of_lt_succ (mem_range.mp hj))).trans (Nat.pow_log_le_self 2 (by omega))
  have hRP : R≤compareP Y := (by dsimp [R]; exact_mod_cast hRN : R≤(⌊compareP Y⌋₊:ℝ)).trans
    (Nat.floor_le (by linarith only [hP]))
  have hlocal (χ : PrimitiveComplexCharacter) (hχ : χ ∈ F) :
      2*wideRadius Y χ.modulus*(C^2*Y)≤2*(compareP Y/R)*C^2 := by
    rw [radius_as_ratio]
    have he : 2*(ratio Y χ.modulus/Y)*(C^2*Y)=2*ratio Y χ.modulus*C^2 := by field_simp
    rw [he]
    have hqr : R≤(χ.modulus:ℝ) := by dsimp [R]; exact_mod_cast (block_bounds hχ).2.1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by linarith only [hP]) hR hqr) (by norm_num)) (sq_nonneg _)
  have hcard : (F.card:ℝ)≤(2*R)^2 := by dsimp [F,R]; exact_mod_cast block_card Y j
  have h2 : (compareP Y)^2≤(Y:ℝ)^(3/4:ℝ) := by
    unfold compareP
    rw [← Real.rpow_natCast ((Y:ℝ)^(11/30:ℝ)) 2,← Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
  calc
    _ ≤ ∑ _χ ∈ F,2*(compareP Y/R)*C^2 := sum_le_sum hlocal
    _ = (F.card:ℝ)*(2*(compareP Y/R)*C^2) := by simp
    _ ≤ (2*R)^2*(2*(compareP Y/R)*C^2) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 8*C^2*(R*compareP Y) := by field_simp; ring
    _ ≤ 8*C^2*((compareP Y)*(compareP Y)) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [sq] using h2) (by positivity)

noncomputable def blockScale (Y : ℕ) := (Y:ℝ)^(319/320:ℝ)*(1+Real.log Y)^15
noncomputable def zetaRight (Y : ℕ) :=
  zeroEnergy (farRight (zetaSet Y) (fun j => j.val.1)) (fun j => j.val.1) Y (wideRadius Y 1)
noncomputable def rightEnergy (Y : ℕ) :=
  zetaRight Y + ∑ χ ∈ families (levels Y),rightCost Y χ

theorem scale_dominate {Y : ℕ} (hY : 1≤Y) {a : ℝ} (ha : a≤319/320) {k : ℕ} (hk : k≤15) :
    (Y:ℝ)^a*(Real.log Y)^k ≤ blockScale Y := by
  have hy : 1≤(Y:ℝ) := by exact_mod_cast hY
  have hl := Real.log_nonneg hy
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hy ha)
    ((pow_le_pow_left₀ hl (by linarith : Real.log (Y:ℝ)≤1+Real.log Y) k).trans
      (pow_le_pow_right₀ (by linarith) hk)) (pow_nonneg hl k) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem block_total :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ Y : ℕ in atTop, ∀ j ∈ range (count ⌊compareP Y⌋₊),
    (∑ χ ∈ conductorBlock Y j,charEnergy Y χ) ≤
      C*blockScale Y + 4*∑ χ ∈ conductorBlock Y j,rightCost Y χ := by
  obtain ⟨K,hK,HK⟩ := char_split
  obtain ⟨L,hL,HL⟩ := block_left
  obtain ⟨M,hM,HM⟩ := block_central
  refine ⟨4*(8*K^2+L+M),by positivity,?_⟩
  filter_upwards [HK,HL,HM,eventually_ge_atTop (16:ℕ)] with Y hs hl hm hY
  intro j hj
  let F := conductorBlock Y j
  let N (χ : PrimitiveComplexCharacter) := 2*wideRadius Y χ.modulus*(K^2*Y)
  have hlocal (χ : PrimitiveComplexCharacter) (hχ : χ ∈ F) :
      charEnergy Y χ≤4*(N χ+leftCost Y χ+centralCost Y χ+rightCost Y χ) := hs χ (block_bounds hχ).1
  have hscale := scale_dominate (by omega : 1≤Y) (by norm_num : (3/4:ℝ)≤319/320) (by decide : 0≤15)
  have h₁ : ∑ χ ∈ F,N χ ≤ (8*K^2)*blockScale Y := (block_noise hY j hj K).trans
    (mul_le_mul_of_nonneg_left (by simpa using hscale) (by positivity))
  have h₂ : ∑ χ ∈ F,leftCost Y χ ≤ L*blockScale Y := (hl j hj).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (scale_dominate (by omega : 1≤Y) (by norm_num) (by decide)) hL.le)
  have h₃ : ∑ χ ∈ F,centralCost Y χ ≤ M*blockScale Y := (hm j hj).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (scale_dominate (by omega : 1≤Y) le_rfl le_rfl) hM.le)
  calc
    _ ≤ ∑ χ ∈ F,4*(N χ+leftCost Y χ+centralCost Y χ+rightCost Y χ) := sum_le_sum hlocal
    _ = 4*((∑ χ ∈ F,N χ)+(∑ χ ∈ F,leftCost Y χ)+(∑ χ ∈ F,centralCost Y χ)+∑ χ ∈ F,rightCost Y χ) := by
      rw [← mul_sum]; simp only [sum_add_distrib]
    _ ≤ _ := by change _≤4*(8*K^2+L+M)*blockScale Y+4*∑ χ ∈ F,rightCost Y χ; linarith only [h₁,h₂,h₃]

theorem principal_height :
    ∀ᶠ Y : ℕ in atTop, 2≤effectiveHeight Y 1 ∧ effectiveHeight Y 1≤(Y:ℝ)^(3/8:ℝ) := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/480)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (2:ℝ)),eventually_ge_atTop (1:ℕ)] with Y hL hY
  change 2≤(Y:ℝ)^(1/480:ℝ) at hL
  have hy : 1≤(Y:ℝ) := by exact_mod_cast hY
  have hP : 1≤compareP Y := Real.one_le_rpow hy (by norm_num)
  refine ⟨?_,(level_height (Y:=Y) (q:=1) le_rfl).trans (Real.rpow_le_rpow_of_exponent_le hy (by norm_num))⟩
  simpa only [effectiveHeight,highCut,ratio,Nat.cast_one,div_one] using
    hL.trans (le_mul_of_one_le_right (Real.rpow_nonneg (Nat.cast_nonneg Y) _) hP)

theorem zeta_total :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ Y : ℕ in atTop, zetaEnergy Y≤C*blockScale Y+4*zetaRight Y := by
  obtain ⟨K,hK,HK⟩ := zeta_split
  obtain ⟨M,hM,HM⟩ := zeta_middle
  let D := 78/Real.log (14/13)
  have hD : 0<D := by dsimp [D]; positivity
  refine ⟨4*(2*K^2+12*D^2+M),by positivity,?_⟩
  filter_upwards [HK,principal_height,eventually_ge_atTop (16:ℕ)] with Y hsplit hh hY
  let T := effectiveHeight Y 1
  let S := zetaSet Y
  let ρ (c : Vx.V1o) := c.val.1
  let r := wideRadius Y 1
  have hr : 0≤r := by dsimp [r,wideRadius]; positivity
  have hT : 2≤T := hh.1
  have hy : 1≤(Y:ℝ) := by exact_mod_cast (show 1≤Y by omega)
  have hp : 0<(Y:ℝ) := by linarith
  have hl : 0≤Real.log (Y:ℝ) := Real.log_nonneg hy
  have hlog : Real.log T ≤ Real.log Y := Real.log_le_log (by linarith)
    (hh.2.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hy (by norm_num : (3/8:ℝ)≤1)))
  have hlow := zeta_left hY hT hr (lower S ρ)
    (fun c hc => (Vx.V5l T c).mp (mem_filter.mp hc).1) (fun c hc => (mem_filter.mp hc).2.le)
  have hmid := HM hY hT hr hh.2 (central S ρ)
    (fun c hc => (Vx.V5l T c).mp (central_strip hc).1) (fun c hc => (central_strip hc).2)
  have h₁ : 2*r*(K^2*Y)≤2*K^2*blockScale Y := by
    have he : 2*r*(K^2*Y)=(2*K^2)*compareP Y := by
      dsimp [r]; rw [radius_as_ratio]; simp only [ratio,Nat.cast_one,div_one]; field_simp
    rw [he]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [pow_zero,mul_one,compareP] using scale_dominate (by omega : 1≤Y)
      (by norm_num : (11/30:ℝ)≤319/320) (by decide : 0≤15)
  have h₂ : zeroEnergy (lower S ρ) ρ Y r ≤ (12*D^2)*blockScale Y := by
    apply hlow.trans
    calc
      12*(D*T*Real.log T)^2 ≤ 12*(D*(Y:ℝ)^(3/8:ℝ)*Real.log Y)^2 := by
        have hLT : 0≤Real.log T := Real.log_nonneg (by linarith)
        gcongr; exact hh.2
      _ = (12*D^2)*((Y:ℝ)^(3/4:ℝ)*(Real.log Y)^2) := by
        rw [mul_pow,mul_pow,← Real.rpow_natCast ((Y:ℝ)^(3/8:ℝ)) 2,← Real.rpow_mul hp.le]
        norm_num; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (scale_dominate (by omega : 1≤Y) (by norm_num) (by decide)) (by positivity)
  have h₃ : zeroEnergy (central S ρ) ρ Y r≤M*blockScale Y := hmid.trans (by
    rw [mul_assoc];exact mul_le_mul_of_nonneg_left (scale_dominate (by omega : 1≤Y) (by norm_num) le_rfl) hM.le)
  change zetaEnergy Y ≤ 4*(2*r*(K^2*Y)+zeroEnergy (lower S ρ) ρ Y r+
    zeroEnergy (central S ρ) ρ Y r+zetaRight Y) at hsplit
  linarith only [hsplit,h₁,h₂,h₃]

theorem full_budget :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ Y : ℕ in atTop, vmMass Y weight ≤ C*(Y:ℝ)^(639/640:ℝ)+4*rightEnergy Y := by
  obtain ⟨A,hA,H⟩ := block_total
  obtain ⟨Z,hZ,HZ⟩ := zeta_total
  refine ⟨(Z+5*A)*65536,by positivity,?_⟩
  filter_upwards [H,HZ,eventually_ge_atTop (16:ℕ),GoldbachGRHBudget.eventually_log_pow_le 16 (1/640) 1
    (by norm_num) (by norm_num)] with Y hblock hz hY hlog
  rw [one_mul] at hlog
  let L := 1+Real.log (Y:ℝ)
  let J := count ⌊compareP Y⌋₊
  have hy : 16≤(Y:ℝ) := by exact_mod_cast hY
  have hy' : 1≤(Y:ℝ) := by linarith
  have hp : 0<(Y:ℝ) := by linarith
  have hL : 1≤L := by dsimp [L]; linarith [Real.log_nonneg hy']
  have hly : 1≤Real.log (Y:ℝ) := V86.V23g _ (by linarith)
  have hP : 1≤compareP Y := Real.one_le_rpow hy' (by norm_num)
  have hf : 1≤⌊compareP Y⌋₊ := Nat.le_floor (by simpa using hP)
  have hfP := Nat.floor_le (by linarith only [hP] : 0≤compareP Y)
  have hPY : compareP Y≤(Y:ℝ) := by simpa only [compareP,Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le hy' (by norm_num : (11/30:ℝ)≤1)
  have hJ : (J:ℝ)≤5*L := (count_cost _ hf).trans (by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact add_le_add le_rfl (Real.log_le_log (by exact_mod_cast hf : 0<(⌊compareP Y⌋₊:ℝ)) (hfP.trans hPY)))
  have hS : 0≤blockScale Y := by dsimp [blockScale]; positivity
  have ht := sum_le_sum hblock
  rw [sum_blocks] at ht
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,sum_blocks] at ht
  rw [vm_account (by omega : 1≤Y)]
  apply (add_le_add hz ht).trans
  change Z*blockScale Y+4*zetaRight Y+((J:ℝ)*(A*blockScale Y)+4*_)≤_
  have hs := mul_le_mul_of_nonneg_right hJ (mul_nonneg hA.le hS)
  have hu : Z*blockScale Y≤Z*L*blockScale Y := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hZ.le hL) hS
  have hla : L^16≤65536*(Y:ℝ)^(1/640:ℝ) := calc
    _ ≤ (2*Real.log (Y:ℝ))^16 := pow_le_pow_left₀ (by linarith) (by dsimp [L]; linarith) 16
    _ = 65536*(Real.log (Y:ℝ))^16 := by rw [mul_pow]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by norm_num)
  have hb : L*blockScale Y≤65536*(Y:ℝ)^(639/640:ℝ) := calc
    _ = (Y:ℝ)^(319/320:ℝ)*L^16 := by change L*((Y:ℝ)^(_ : ℝ)*L^15)=_; ring
    _ ≤ (Y:ℝ)^(319/320:ℝ)*(65536*(Y:ℝ)^(1/640:ℝ)) := mul_le_mul_of_nonneg_left hla (by positivity)
    _ = _ := by rw [mul_left_comm,← Real.rpow_add hp]; norm_num
  have hh := mul_le_mul_of_nonneg_left hb (by positivity : 0≤Z+5*A)
  unfold rightEnergy
  linarith only [hu,hs,hh]

/-- Only the energy of zeros strictly to the right of seven eighths remains. -/
theorem of_far_right (h : ∃ A a : ℝ, 0<A ∧ 0<a ∧
    ∀ᶠ Y : ℕ in atTop,rightEnergy Y≤A*(Y:ℝ)^(1-a)) :
    ∀ e : ℝ, 0<e → ∃ N : ℕ, ∀ n≥N, Even n → -(e*(n:ℝ))≤(band n).re := by
  obtain ⟨K,hK,H⟩ := full_budget
  obtain ⟨A,a,hA,ha,HR⟩ := h
  let c : ℝ := min a (1/640)
  have hc : 0<c := lt_min ha (by norm_num)
  have hca : c≤a := min_le_left _ _
  have hc₁ : c≤1/640 := min_le_right _ _
  apply of_vm
  refine ⟨weight,K+4*A,c,by positivity,hc,by linarith,weight_le,weight_flat,weight_one,?_⟩
  filter_upwards [H,HR,eventually_ge_atTop (1:ℕ)] with Y hB hR hY
  have hx : 1≤(Y:ℝ) := by exact_mod_cast hY
  have h₁ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
    (by linarith : (639/640:ℝ)≤1-c)) hK.le
  have h₂ := hR.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
    (by linarith : 1-a≤1-c)) hA.le)
  linarith only [hB,h₁,h₂]

/-- This is the statement of the published all-character nonvanishing theorem,
with its pole exception; it is not assumed by the finite-energy bounds. -/
def SevenEighths : Prop := ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ},
    (7/8:ℝ)<s.re → ¬(χ=1 ∧ s=1) → DirichletCharacter.LFunction χ s≠0

theorem right_empty {ι : Type} (s : Finset ι) (ρ : ι → ℂ) (h : ∀ i, (ρ i).re≤7/8) :
    farRight s ρ=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact (mem_filter.mp hi).2 (h i)

theorem zeroEnergy_empty {ι : Type} (ρ : ι → ℂ) (Y : ℕ) (r : ℝ) : zeroEnergy ∅ ρ Y r=0 := by
  simp [zeroEnergy,arcEnergy,mellinSum]

theorem rightEnergy_vanishes (h : SevenEighths) (Y : ℕ) : rightEnergy Y=0 := by
  have hz (c : Vx.V1o) : c.val.1.re≤7/8 := by
    apply le_of_not_gt
    intro hr
    have hn : c.val.1≠1 := by
      intro he
      have hlt := c.property.1.2.1
      simp [he] at hlt
    have hh := h (1 : DirichletCharacter ℂ 1) hr (fun hh => hn hh.2)
    rw [DirichletCharacter.LFunction_modOne_eq] at hh
    exact hh c.property.1.2.2
  have hc (χ : PrimitiveComplexCharacter) (i : ℕ) : ((V1 χ).zeros i).re≤7/8 := by
    let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
    apply le_of_not_gt
    intro hr
    exact h χ.character hr (fun hh => χ.nontrivial hh.1) ((V1 χ).actual_zero i)
  have hce (χ : PrimitiveComplexCharacter) : rightCost Y χ=0 := by
    rw [rightCost,right_empty _ _ (hc χ),zeroEnergy_empty]
  simp only [rightEnergy,zetaRight,right_empty _ _ hz,zeroEnergy_empty,hce,sum_const_zero,add_zero]

theorem of_seven_eighths (h : SevenEighths) :
    ∀ e : ℝ, 0<e → ∃ N : ℕ, ∀ n≥N, Even n → -(e*(n:ℝ))≤(band n).re := by
  apply of_far_right
  refine ⟨1,1,by norm_num,by norm_num,Eventually.of_forall fun Y => ?_⟩
  rw [rightEnergy_vanishes h]; norm_num

end Riesz

end CharacterMean

end SmoothTransfer

end GoldbachWideEnergy
