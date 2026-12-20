import ReciprocalSums.KummerTheory.Tower
import ReciprocalSums.Descent.ComplexMultiplication.CMVelu

/-! Change of marked period frame across any homothety.
The signed ordinate scale belongs to the SAME algebraic closure as the
finite tables; it is a unit and fixed by inertia, not just up to sign.
Neither basis is required to be the transported basis of the other. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section

namespace ReciprocalSums.ComplexMultiplication.Norm
open PeriodPair ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.CM ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.CM.RealSlope
open ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.Frobenius ReciprocalSums.Selmer
open scoped Classical

variable {k : Type} [Field k] {ρ : ZI →+* k} {q : ℕ}
  {L M : PeriodPair} {a b d e c z : ℂ} {ι : AA →+* ℂ}

theorem similar_deriv (hc : c≠0) (hL : ∀ z : ℂ, c*z∈M.lattice ↔ z∈L.lattice)
    (z : ℂ) : c^3*℘'[M] (c*z)=℘'[L] z := by
  let f : L.lattice ≃ M.lattice :=
    { toFun := fun t => ⟨c*t,(hL t).mpr t.property⟩
      invFun := fun s => ⟨s.val/c,(hL _).mp (by rw [mul_div_cancel₀ _ hc];exact s.property)⟩
      left_inv := fun t => Subtype.ext (mul_div_cancel_left₀ _ hc)
      right_inv := fun s => Subtype.ext (mul_div_cancel₀ _ hc) }
  refine (f.hasSum_iff.mpr ((M.hasSum_derivWeierstrassP (c*z)).mul_left (c^3))).unique ?_
  refine (L.hasSum_derivWeierstrassP z).congr_fun fun t => ?_
  change c^3*(-2/(c*z-c*t.val)^3)= -2/(z-t.val)^3
  rw [←mul_sub,mul_pow,←mul_div_assoc,mul_div_mul_left _ _ (pow_ne_zero 3 hc)]

private def Branch (m x : AA) : Prop := x=0 ∨ x=1 ∨ x=m

private theorem branch_diff {m x y : AA} (hb : Clean ρ m)
    (hx : Branch m x) (hy : Branch m y) (hn : x≠y) : UnitAt ρ (x-y) := by
  have n {t : AA} (h : UnitAt ρ t) : UnitAt ρ (-t) := by
    obtain ⟨v,hv,he⟩ := h
    exact ⟨-v,neg_ne_zero.mpr hv,he.neg⟩
  have one : UnitAt ρ 1 := ⟨1,one_ne_zero,Sp.one ρ⟩
  rcases hx with h|h|h <;> rcases hy with g|g|g <;> rw [h,g] at hn ⊢
  · exact (hn rfl).elim
  · rw [zero_sub];exact n one
  · rw [zero_sub];exact n hb.1
  · rw [sub_zero];exact one
  · exact (hn rfl).elim
  · exact hb.2
  · rw [sub_zero];exact hb.1
  · rw [←neg_sub 1 m];exact n hb.2
  · exact (hn rfl).elim

private theorem branch_fix {m x : AA} {g : GI} (h : g m=m) (hx : Branch m x) :
    g x=x := by
  rcases hx with h'|h'|h' <;> rw [h']
  · exact map_zero g
  · exact map_one g
  · exact h

private def atMark (L M : PeriodPair) (a b c z : ℂ) :=
  (c^2*℘[M] z-℘[L] a)/(℘[L] b-℘[L] a)

private theorem atMark_sub (L M : PeriodPair) (a b c x y : ℂ) :
    atMark L M a b c x-atMark L M a b c y =
      c^2*(℘[M] x-℘[M] y)/(℘[L] b-℘[L] a) := by
  rw [atMark,atMark,←sub_div,sub_sub_sub_cancel_right,mul_sub]

private theorem marked_value (A : Frame ι L a b)
    (hc : c≠0) (hL : ∀ z : ℂ, c*z∈M.lattice ↔ z∈L.lattice)
    (hz : z∉M.lattice) (ht : z+z∈M.lattice) :
    ∃ x : AA, Branch A.μ x ∧ ι x=atMark L M a b c z := by
  let t := z/c
  have h : c*t=z := mul_div_cancel₀ _ hc
  have hn : t∉L.lattice := fun e => hz (by rw [←h]; exact (hL _).mpr e)
  have hp : t+t∈L.lattice := (hL _).mp (by rw [mul_add,h];exact ht)
  have hv : WP.x L a b t = atMark L M a b c z := by
    rw [WP.x,atMark,← WP.similarP hc hL t,h]
  have eq := (WP.cubic_x L A.D.ha A.D.ta A.D.hb A.D.tb A.D.hd hn).symm
  rw [WP.zero_two L hp,zero_div,zero_pow (by decide : 2≠0)] at eq
  have f := (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr A.D.hd)
  rw [mul_eq_zero,mul_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero] at f
  rcases f with (((h'|h')|h')|h')
  · norm_num at h'
  · exact ⟨0,Or.inl rfl,(map_zero ι).trans (h'.symm.trans hv)⟩
  · exact ⟨1,Or.inr (Or.inl rfl),(map_one ι).trans (h'.symm.trans hv)⟩
  · exact ⟨A.μ,Or.inr (Or.inr rfl),A.eq.trans (h'.symm.trans hv)⟩

/-- Algebraic affine change of chart, including the signed y-scale, on
all levels. At infinity the comparison is an equality of zero loci. -/
structure MarkShift (ρ : ZI →+* k) (A : Frame ι L a b) (D : Frame ι M d e)
    (c : ℂ) (x r : AA) : Prop where
  scale : ι r=c*D.D.r/A.D.r
  unit : UnitAt ρ r
  shift : ι x=(c^2*℘[M] d-℘[L] a)/(℘[L] b-℘[L] a)
  integral : x ∈ store ρ
  fixed : ∀ g : GI, Inertia ρ g → g x=x ∧ g r=r
  table : ∀ (t : grid L) (s : grid M), (s:ℂ)=c*(t:ℂ) →
    let P := A.D.table ι A.eq t
    let Q := D.D.table ι D.eq s
    (P=0 ↔ Q=0) ∧ (P≠0 →
      r^2 * (Frame.pair Q).1 = (Frame.pair P).1-x ∧
      r^3 * (Frame.pair Q).2 = (Frame.pair P).2)

private theorem coordinates (A : Frame ι L a b) (D : Frame ι M d e)
    (hc : c≠0) (hL : ∀ z : ℂ, c*z∈M.lattice ↔ z∈L.lattice)
    {x r : AA} (hx : ι x=atMark L M a b c d) (hr : ι r=c*D.D.r/A.D.r)
    (t : grid L) (s : grid M) (he : (s:ℂ)=c*(t:ℂ)) :
    let P := A.D.table ι A.eq t
    let Q := D.D.table ι D.eq s
    (P=0 ↔ Q=0) ∧ (P≠0 →
      r^2 * (Frame.pair Q).1 = (Frame.pair P).1-x ∧
      r^3 * (Frame.pair Q).2 = (Frame.pair P).2) := by
  dsimp only
  refine ⟨by rw [A.D.zero,D.D.zero,he,hL],?_⟩
  intro h
  have ht : (t:ℂ)∉L.lattice := fun a => h ((A.D.zero ι A.eq t).mpr a)
  have hs : (s:ℂ)∉M.lattice := by rw [he,hL];exact ht
  obtain ⟨hu,hv⟩ := ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu.coords A t ht
  obtain ⟨hw,hj⟩ := ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu.coords D s hs
  constructor
  · apply ι.injective
    rw [map_mul,map_pow,map_sub,hu,hw,hr,hx,div_pow,mul_pow,D.D.sq,A.D.sq,
      WP.x,WP.x,atMark,←WP.similarP hc hL t,←he]
    have h₁ := sub_ne_zero.mpr A.D.hd
    have h₂ := sub_ne_zero.mpr D.D.hd
    field_simp
    ring
  · apply ι.injective
    rw [map_mul,map_pow,hj,hv,hr,Mark.y,Mark.y,←D.D.sq,←A.D.sq,
      ←similar_deriv hc hL t,←he]
    have h₁ := A.D.rne
    have h₂ := D.D.rne
    field_simp

variable [CharP k q]

theorem remark_scale (hq : 2<q) (A : Frame ι L a b) (hb : OldAt ρ q A.μ)
    (D : Frame ι M d e) (hc : c≠0) (hL : ∀ z : ℂ, c*z∈M.lattice ↔ z∈L.lattice) :
    OldAt ρ q D.μ ∧ ∃ x r : AA, MarkShift ρ A D c x r := by
  let _ : Fact q.Prime := ⟨CharP.char_is_prime_of_two_le k q hq.le⟩
  have h2 : ¬q∣2 := fun h => hq.not_ge (Nat.le_of_dvd (by decide) h)
  have ht : d+e+(d+e)∈M.lattice := by
    convert M.lattice.add_mem D.D.ta D.D.tb using 1
    abel
  obtain ⟨x,hx,ex⟩ := marked_value A hc hL D.D.ha D.D.ta
  obtain ⟨y,hy,ey⟩ := marked_value A hc hL D.D.hb D.D.tb
  obtain ⟨w,hw,ew⟩ := marked_value A hc hL D.D.third.1 ht
  have diff {u v : AA} {i j : ℂ} (hu : ι u=atMark L M a b c i)
      (hv : ι v=atMark L M a b c j) (hn : ℘[M] i≠℘[M] j) : u≠v := by
    intro h
    have e₀ := congrArg ι (sub_eq_zero.mpr h)
    rw [map_sub,map_zero,hu,hv,atMark_sub] at e₀
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hc) (sub_ne_zero.mpr hn))
      (sub_ne_zero.mpr A.D.hd) e₀
  have yx := branch_diff hb.1 hy hx (diff ey ex D.D.hd)
  have wx := branch_diff hb.1 hw hx (diff ew ex D.D.third.2.1)
  have yw := branch_diff hb.1 hy hw (diff ey ew D.D.third.2.2)
  have he : D.μ=(w-x)/(y-x) := by
    apply ι.injective
    rw [map_div₀,map_sub,map_sub,D.eq,D.D.third_value,WP.x,ew,ex,ey,atMark_sub,atMark_sub,
      div_div_div_cancel_right₀ (sub_ne_zero.mpr A.D.hd),
      mul_div_mul_left _ _ (pow_ne_zero 2 hc)]
  have hg (g : GI) (h : Inertia ρ g) : g x=x ∧ g y=y ∧ g w=w := by
    obtain ⟨hu,_⟩ := hb.2 g h
    exact ⟨branch_fix hu hx,branch_fix hu hy,branch_fix hu hw⟩
  have hd : Clean ρ D.μ := by
    rw [he]
    refine ⟨wx.div yx,?_⟩
    rw [show 1-(w-x)/(y-x)=(y-w)/(y-x) by
      have hn := yx.ne
      field_simp
      ring]
    exact yw.div yx
  have hf : OldAt ρ q D.μ := by
    refine old_of_clean hq hd ?_
    intro g h
    obtain ⟨h₁,h₂,h₃⟩ := hg g h
    rw [he,map_div₀,map_sub,map_sub,h₁,h₂,h₃]
  have hr : ∃ r : AA, ι r=c*D.D.r/A.D.r := by
    obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (y-x) (show 0<2 by decide)
    have eq : ι v ^2 = (c*D.D.r/A.D.r)^2 := by
      rw [←map_pow,hv,map_sub,ey,ex,atMark_sub,div_pow,mul_pow,D.D.sq,A.D.sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
    · exact ⟨v,h⟩
    · exact ⟨-v,by rw [map_neg,h,neg_neg]⟩
  obtain ⟨r,hr⟩ := hr
  have hr2 : r^2 = y-x := by
    apply ι.injective
    rw [map_pow,map_sub,hr,ey,ex,atMark_sub,div_pow,mul_pow,D.D.sq,A.D.sq]
  have hur : UnitAt ρ r := by
    obtain ⟨t,ht,ht'⟩ := yx
    rw [←hr2] at ht'
    exact TameLine.unit_of_pow (q:=q) (by decide : 0<2) ht' ht
  refine ⟨hf,x,r,hr,hur,ex,?_,?_,coordinates A D hc hL ex hr⟩
  · rcases hx with hx|hx|hx <;> rw [hx]
    · exact (store ρ).zero_mem
    · exact (store ρ).one_mem
    · exact hb.1.1.good
  intro g h
  obtain ⟨h₁,h₂,_⟩ := hg g h
  obtain ⟨t,ht,ht'⟩ := hur
  refine ⟨h₁,TameLine.separate h2 (ht'.transfer (σ:=g) (RingHom.id k) h) ht' ht ?_⟩
  rw [←map_pow,hr2,map_sub,h₁,h₂]

theorem remark (hq : 2<q) (A : Frame ι L a b) (hb : OldAt ρ q A.μ)
    (D : Frame ι M d e) (hL : L.lattice=M.lattice) : OldAt ρ q D.μ :=
  (remark_scale hq A hb D one_ne_zero (by intro z;rw [one_mul,hL])).1

end ReciprocalSums.ComplexMultiplication.Norm
