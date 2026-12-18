import ReceiverSplitOdd
import DotsRamOrbit

/-! RR40. Direct trace with the exact leading coefficient, including
the exponent where Gauss division first has a unit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace DotsCurve.Center.Receiver.CM.AxisPair.Ray
open Tate Filter AstraSelmer G5.AstraFrob IntermediateField IsUltrametricDist
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical Topology
local notation "K₂" => ℂ_[2]

variable {n:ℕ} {χ:Quad ℚ} {ρ:AA→+*K₂}
    {v:cutGroup χ→M (n+1)} {x:M (n+1)→AA} {Y Z:M (n+1)→K₂} {r:ℝ}

open Polynomial

theorem chart_lead {m:ℕ} (X Y:M m→K₂) (hi:Function.Injective X) :
    (chartPoly X (fun t=>derivRow X t * Y t)).coeff (2^m-1) = ∑ t,Y t := by
  rw [chartPoly,Lagrange.interpolate_eq_sum,finsetSum_coeff]
  refine Finset.sum_congr rfl (fun t ht=>?_)
  have hD : derivRow X t≠0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi₀=>sub_ne_zero.mpr
      (hi.ne (Finset.mem_erase.mp hi₀).1.symm)
  have hm : (Lagrange.nodal (Finset.univ.erase t) X).coeff (2^m-1)=1 := by
    have h₀ := Lagrange.nodal_monic (s:=Finset.univ.erase t) (v:=X)
    change (Lagrange.nodal (Finset.univ.erase t) X).coeff
      (Lagrange.nodal (Finset.univ.erase t) X).natDegree=1 at h₀
    simpa only [Lagrange.natDegree_nodal,Finset.card_erase_of_mem ht,
      Finset.card_univ,M,ZMod.card] using h₀
  rw [coeff_C_mul,←Lagrange.nodal_eq,hm,mul_one]
  exact mul_div_cancel_left₀ _ hD

def normTrace (Y:M (n+1)→K₂) := ((2:K₂)^(n+2:ℕ))⁻¹*(∑ t,Y t)

theorem Pen.spectrum (d:Pen ρ v x r) (h:Cut (ρ ∘ x) 0 (2^n)) (hy:Row ρ v Y)
    (t:M (n+1)) :
    normTrace Y ∈ Set.range (algebraMap ℚ_[2] K₂) ∧
    ‖normTrace Y‖*(1/2:ℝ)≤‖Y t‖ ∧
    (‖Y t‖=1/2 → ‖normTrace Y‖=1) := by
  let X := ρ ∘ x
  let m := (2:ℕ)^(n+1)
  let Z := fun u=>derivRow X u*Y u
  let c := fun i=> (chartPoly X Z).coeff i
  let b := fun i=>((2:K₂)^(n+2))⁻¹*c i
  have hi : Function.Injective X := ρ.injective.comp d.inj
  have hc : RationalChart X Z := d.chart ((d.move.row ρ).derivRow.mul hy)
  have hr (i:ℕ) : b i ∈ Set.range (algebraMap ℚ_[2] K₂) := by
    obtain ⟨u,hu⟩ := hc i
    exact ⟨((2:ℚ_[2])^(n+2))⁻¹*u,by simp only [b,c,map_mul,map_inv₀,map_pow,map_ofNat,hu]⟩
  have hb : b (m-1)=normTrace Y := congrArg (((2:K₂)^(n+2))⁻¹*·) (chart_lead X Y hi)
  have hd : ‖derivRow X t‖=(1/2:ℝ)^(n+2)/r :=
    Tate.Orbit.different d.pos d.pow (fun _ hi=>d.base h hi) d.rev t
  have h₂ := two_norm
  have hpos := d.pos
  have hscale (i:ℕ) :
      ‖b i‖*r^(i+1)=(‖c i‖*r^i)*((1/2:ℝ)^(n+2))⁻¹*r := by
    rw [show b i=((2:K₂)^(n+2))⁻¹*c i from rfl,norm_mul,norm_inv,norm_pow,h₂,pow_succ r i]
    ring
  have hZ : ‖Z t‖*((1/2:ℝ)^(n+2))⁻¹*r=‖Y t‖ := by
    dsimp only [Z]
    rw [norm_mul,hd]
    field_simp
  have hp := hc.parts hi d.mag d.toScale t
  rw [←hb]
  refine ⟨hr _,?_,?_⟩
  · have hm : 1 ≤ m := Nat.succ_le_of_lt (by dsimp [m]; positivity)
    have hs : (1:ℝ)/2=r^(m-1+1) := by rw [Nat.sub_add_cancel hm]; exact d.pow.symm
    rw [hs,hscale]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hp.2.1 (m-1) (Nat.sub_lt (by dsimp [m]; positivity) (by decide))) (by positivity))
      hpos.le).trans_eq hZ
  · intro hY
    obtain ⟨i,hi₀,hc₀⟩ := hp.2.2
    have hu : ‖b i‖*r^(i+1)=1/2 := by
      rw [hscale,show ‖c i‖*r^i=‖Z t‖ from hc₀,hZ,hY]
    have htop : i+1=m := by
      by_contra hne
      have hl : i+1 < m := by exact lt_of_le_of_ne (Nat.succ_le_of_lt hi₀) hne
      have hl₁ := d.toScale.larger hl
      have hl₂ := pow_lt_one₀ hpos.le d.toScale.lt (Nat.succ_ne_zero i)
      have hgap : ‖b i‖<1 := by
        refine lt_of_mul_lt_mul_right ?_ (pow_pos hpos (i+1)).le
        rw [hu,one_mul]
        exact hl₁
      have hco := rat_gap (hr i) hgap
      have hv := mul_le_mul_of_nonneg_right hco (pow_pos hpos (i+1)).le
      rw [hu] at hv
      exact not_lt.mpr hv (by simpa only [mul_one] using mul_lt_mul_of_pos_left hl₂ (by norm_num:(0:ℝ)<1/2))
    rw [htop, show r^m=1/2 from d.pow] at hu
    rw [show m-1=i by omega]
    linarith

def corr (Y:M (n+1)→K₂) (s:M (n+1)) : K₂ :=
  normTrace (fun t=>Y (t+s)*Y t)

theorem corr_diff (Y:M (n+1)→K₂) (s:M (n+1)) (k:ℕ) :
    iterGap k (corr Y) s = normTrace (fun t=>iterGap k Y (t+s)*Y t) := by
  induction k generalizing s with
  | zero => rfl
  | succ i ih =>
    rw [diff_succ,diff_succ]
    change iterGap i (corr Y) (s+1)-iterGap i (corr Y) s=_
    rw [ih,ih,normTrace,normTrace,normTrace,←mul_sub,←Finset.sum_sub_distrib]
    refine congrArg (_*·) (Finset.sum_congr rfl (fun t _=>?_))
    rw [←sub_mul,←add_assoc]
    rfl

theorem corr_sign (ha:ReverseSign Y) : ReverseSign (corr Y) := by
  intro s
  simp only [corr,normTrace,←add_assoc,ha _,neg_mul,Finset.sum_neg_distrib,mul_neg]

theorem Pen.corr_rat (d:Pen ρ v x r) (h:Cut (ρ ∘ x) 0 (2^n))
    (hy:Row ρ v Y) (ha:ReverseSign Y) (hb:Bdd Y)
    {c:ℕ} (hcut:Cut Y c (2^n)) (hc:c<2^n) :
    ∀s,∃q:ℤ_[2],incl q=corr Y s := by
  intro s
  have hp := d.spectrum h ((hy.turn s).mul hy) 0
  obtain ⟨q,hq⟩ := hp.1
  change algebraMap ℚ_[2] K₂ q=corr Y s at hq
  refine ⟨⟨q,?_⟩,hq⟩
  have hlt : ‖corr Y s‖*(1/2:ℝ)<1 := by
    refine hp.2.1.trans_lt ?_
    rw [norm_mul,d.exact_value h hy ha hb hc hcut,d.exact_value h hy ha hb hc hcut,←pow_add]
    exact pow_lt_one₀ d.pos.le d.toScale.lt (by omega)
  have h₀ : ‖corr Y s*(2:K₂)‖≤1/2 := by
    have h₂ := two_norm
    refine rat_gap ⟨q*2,by rw [map_mul,map_ofNat,hq]⟩ ?_
    rw [norm_mul,h₂]
    exact hlt
  have h₂ := two_norm
  rw [norm_mul,h₂,←hq,show ‖algebraMap ℚ_[2] K₂ q‖=‖q‖ from PadicComplex.norm_extends' 2 q] at h₀
  change ‖q‖ ≤ (1:ℝ)
  linarith only [h₀]

theorem Pen.corr_top (d:Pen ρ v x r) (h:Cut (ρ ∘ x) 0 (2^n))
    (hy:Row ρ v Y) (ha:ReverseSign Y) (hb:Bdd Y)
    {c k:ℕ} (hcut:Cut Y c (2^n)) (hk:2*c+k+1=2^n) (s:M (n+1)) :
    ‖iterGap k (corr Y) s‖=1 := by
  rw [corr_diff]
  apply (d.spectrum h (((hy.delta k).turn s).mul hy) 0).2.2
  rw [norm_mul,d.digits h hy ha hb hcut (by omega),
    d.exact_value h hy ha hb (by omega) hcut,←pow_add,←d.pow]
  congr 1
  rw [pow_succ]
  omega

theorem Pen.corr_cut (d:Pen ρ v x r) (h:Cut (ρ ∘ x) 0 (2^n))
    (hy:Row ρ v Y) (ha:ReverseSign Y) (hb:Bdd Y)
    {c:ℕ} (hcut:Cut Y c (2^n)) (hc:2*c<2^n) :
    Cut (corr Y) (2*c) (2^n) := by
  intro i
  constructor
  · intro hs
    by_contra! hlt
    have hp := (hs.up (j:=2^n-1-2*c) (by omega)) 0
    rw [d.corr_top h hy ha hb hcut (by omega)] at hp
    norm_num at hp
  intro hle s
  rw [corr_diff]
  have ht := d.spectrum h (((hy.delta i).turn s).mul hy) 0
  apply rat_gap ht.1
  have hlt : ‖iterGap i Y (0+s)*Y 0‖<1/2 := by
    rw [norm_mul,←d.pow]
    refine (mul_le_mul_of_nonneg_right (d.advance hy i (0+s)) (norm_nonneg _)).trans_lt ?_
    rw [d.exact_value h hy ha hb (by omega) hcut,d.exact_value h hy ha hb (by omega)
      hcut,←pow_add,←pow_add]
    exact d.toScale.down (by rw [pow_succ];omega)
  have hb' := ht.2.1.trans_lt hlt
  linarith

#print axioms chart_lead
#print axioms Pen.spectrum
#print axioms Pen.corr_rat
#print axioms Pen.corr_top
#print axioms Pen.corr_cut
end DotsCurve.Center.Receiver.CM.AxisPair.Ray