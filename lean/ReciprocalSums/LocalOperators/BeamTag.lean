import ReciprocalSums.LocalOperators.Metric
import ReciprocalSums.LocalOperators.Dial
import ReciprocalSums.DescentCohomology.CTHarbour

/-! Removing the unit in the original dyadic coordinate.
No unit is inserted in the tame coordinate. The origins and antipodes
hold literally; congruences apply only to truncating the tame clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Pass.Lens
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Wire Filter
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open scoped Classical
local notation "O" => ℤ_[2]
variable {n:ℕ} {p:ArithmeticFiber n} (L:Lens p) (u:Oˣ)

theorem unit_middle (n:ℕ):
    PadicInt.toZModPow (n+1) u.val * 2^n=2^n:=by
  have h₁:PadicInt.toZModPow 1 u.val=1:=
    (show ∀z:ZMod (2^1),z≠0→z=1 by decide) _ (u.isUnit.map (PadicInt.toZModPow 1)).ne_zero
  have h₂:(2:O)∣u.val-1:=by
    rw [←map_one (PadicInt.toZModPow 1),←sub_eq_zero,←map_sub,
      ←RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at h₁
    simpa only [pow_one,Nat.cast_ofNat] using h₁
  have h₃:(2:O)^(n+1)∣(u.val-1)*2^n:=by
    rw [pow_succ']
    exact mul_dvd_mul h₂ (dvd_refl _)
  rw [←Ideal.mem_span_singleton,show (2:O)=((2:ℕ):O) by norm_num,
    ←PadicInt.ker_toZModPow,RingHom.mem_ker,map_mul,map_sub,map_one,map_pow,
    map_natCast,Nat.cast_ofNat,sub_mul,one_mul,sub_eq_zero] at h₃
  exact h₃

def unbeam (k h:ℕ) (i:Address n h):L.space k:=
  L.phaseI k h (Pulse.unbeam u (n+1) i.1,i.2)

theorem unbeam_origin (k h:ℕ):L.unbeam u k h 0=1:=by
  change L.phaseI k h (PadicInt.toZModPow (n+1) (↑u⁻¹:O)*0,0)=1
  rw [mul_zero,L.phaseI_zero]

theorem unbeam_flip (k h:ℕ) (i:Address n h):
    L.unbeam u k h (i+(2^n,0))= -L.unbeam u k h i:=by
  change L.phaseI k h (PadicInt.toZModPow (n+1) (↑u⁻¹:O)*(i.1+2^n),i.2+0)=_
  rw [mul_add,unit_middle]
  exact L.phaseI_flip k h (Pulse.unbeam u (n+1) i.1,i.2)

theorem unbeam_mid (k h:ℕ):L.unbeam u k h (2^n,0)= -1:=by
  simpa only [zero_add,L.unbeam_origin] using L.unbeam_flip u k h 0

theorem unbeam_law {k h e:ℕ}
    (ht:(2:L.space k)^e∣(1+AdjoinRoot.root (L.raised k))^(2^h:ℕ)-1)
    (i j:Address n h):
    (2:L.space k)^e∣L.unbeam u k h (i+j)-L.unbeam u k h i*L.unbeam u k h j:=by
  simp only [unbeam,Prod.fst_add,Prod.snd_add,Pulse.unbeam,mul_add]
  exact L.phaseI_add ht (Pulse.unbeam u (n+1) i.1,i.2) (Pulse.unbeam u (n+1) j.1,j.2)

theorem unbeam_keep {k:ℕ} (hk:0<k) (e:ℕ):
    ∀ᶠ b:ℕ in atTop,∀h:ℕ,∀hb:b≤h,∀i:Address n h,
      (2:L.space k)^e∣ L.unbeam u k h i-L.unbeam u k b (keep (n+1) hb i):=by
  filter_upwards [L.turns hk e] with b hb
  intro h hh i
  have hc:(i.2.val:ZMod (2^b))=Solving.shrink hh i.2:=by
    let f:=ZMod.castHom (pow_dvd_pow 2 hh) (ZMod (2^b))
    change _=f i.2
    rw [←map_natCast f,ZMod.natCast_zmod_val]
  have hd:=L.phaseI_at hb (Pulse.unbeam u (n+1) i.1).val i.2.val
  rw [ZMod.natCast_zmod_val,hc] at hd
  rw [←dvd_neg,neg_sub]
  exact hd

theorem unbeam_actual {k h:ℕ} (hh:n+1≤h) (x:O) (y:ZMod (2^h)):
    L.unbeam u k h (PadicInt.toZModPow (n+1) (u.val*x),y)=
    (1+AdjoinRoot.root (L.raised k))^y.val*
      AdjoinRoot.of (L.raised k) (character O n^(PadicInt.toZModPow h x).val):=by
  let f:=PadicInt.toZModPow (n+1) (p:=2)
  have hi:Pulse.unbeam u (n+1) (f (u.val*x))=f x:=by
    change f (↑u⁻¹:O)*f (u.val*x)=f x
    rw [←map_mul,←mul_assoc,Units.inv_mul,one_mul]
  have hm:((PadicInt.toZModPow h x).val:ZMod (2^(n+1)))=f x:=by
    exact (ZMod.cast_eq_val _).symm.trans (PadicInt.cast_toZModPow (p:=2) _ _ hh _)
  change L.phaseI k h (Pulse.unbeam u (n+1) (f (u.val*x)),y)=_
  rw [hi]
  change (1+AdjoinRoot.root (L.raised k))^y.val*
    AdjoinRoot.of (L.raised k) (character O n^(f x).val)=_
  rw [←hm,modular_power _ (character_primitive O n).pow_eq_one]

end ReciprocalSums.DescentCohomology.Pass.Lens
end

/-! Read a signed physical row from the exact limiting
sheet via one fixed bounded quotient. The same dyadic and tame
addresses are retained and no interpolation at the center is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Pass.Lens
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Wire Filter
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair ReciprocalSums.DescentCohomology.Ink PowerSeries
open scoped Classical
local notation "O" => ℤ_[2]
variable {n:ℕ} {p:ArithmeticFiber n} (L:Lens p) (u:Oˣ) {k:ℕ}
    (φ:PowerSeries (Store n)→+*L.space k)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (L.raised k) g)

def rowsEquiv (u:Oˣ) (n:ℕ) : I n ≃ I n where
  toFun i:=Pulse.unbeam u n i
  invFun i:=PadicInt.toZModPow n u.val*i
  left_inv i:=by
    change PadicInt.toZModPow n u.val*(PadicInt.toZModPow n (↑u⁻¹:O)*i)=i
    rw [←mul_assoc,←map_mul,Units.mul_inv,map_one,one_mul]
  right_inv i:=by
    change PadicInt.toZModPow n (↑u⁻¹:O)*(PadicInt.toZModPow n u.val*i)=i
    rw [←mul_assoc,←map_mul,Units.inv_mul,map_one,one_mul]

include hφ
theorem inside (x:Store n):
    φ (C x)=AdjoinRoot.of (L.raised k) x:=by
  have hx:=hφ (Polynomial.C x)
  rw [Polynomial.coe_C,AdjoinRoot.mk_C] at hx
  exact hx

theorem read_dyadic :
    φ (wheel n (1+X))=AdjoinRoot.of (L.raised k) (character O n):=by
  have hf:swapVars O (1+X)=C (1+X):=by rw [map_add,map_one,swap_X,map_add,map_one]
  change φ (PowerSeries.map (arrow n) (swapVars O (1+X)))=_
  rw [hf,PowerSeries.map_C,L.inside φ hφ]
  exact congrArg (AdjoinRoot.of (L.raised k)) (specialize_generator (two_mem two_adic_irreducible) n)

theorem read_tame :
    φ (wheel n (C (1+X)))=1+AdjoinRoot.root (L.raised k):=by
  have hh:=hφ Polynomial.X
  rw [Polynomial.coe_X,AdjoinRoot.mk_X] at hh
  rw [map_add,map_one,map_add,map_one,pivot,map_add,map_one,hh]

theorem read_constant (x:O) :
    φ (wheel n (C (C x)))=algebraMap O (L.space k) x:=by
  have hf:=specialize_polynomial (two_mem two_adic_irreducible) n (Polynomial.C x)
  rw [Polynomial.coe_C,AdjoinRoot.mk_C] at hf
  change φ (PowerSeries.map (arrow n) (swapVars O (C (C x))))=_
  rw [swap_c,PowerSeries.map_C,L.inside φ hφ]
  exact congrArg (AdjoinRoot.of (L.raised k)) hf

def readRow := (φ.comp (wheel n)).comp (PowerSeries.C (R:=PowerSeries O))

theorem single_line {h:ℕ} (z:I h→O) (j:I (n+1)):
    (∑y:I h,z y • L.unbeam u k h (j,y))=
     L.readRow φ (stamp z)*φ (wheel n (1+X))^(Pulse.unbeam u (n+1) j).val:=by
  rw [stamp,map_sum,Finset.sum_mul,L.read_dyadic φ hφ]
  refine Finset.sum_congr rfl fun y _=>?_
  rw [map_mul,map_pow]
  change z y • L.phaseI k h (Pulse.unbeam u (n+1) j,y)=
    φ (wheel n (C (C (z y))))*φ (wheel n (C (1+X)))^y.val*_
  rw [L.read_tame φ hφ,L.read_constant φ hφ,Algebra.smul_def,mul_assoc]
  simp only [phaseI,ray,map_pow]

theorem from_sheet (hk:0<k) (e:ℕ):
    ∀ᶠ h:ℕ in atTop,∀z:Address n h→O,∀P:I (n+1)→PowerSeries O,
      (∀j, wrap h ∣ P (Pulse.unbeam u (n+1) j)-stamp (fun y:I h=>z (j,y))) →
      (2:L.space k)^e ∣ (∑i,z i • L.unbeam u k h i)-φ (wheel n (stamp P)):=by
  filter_upwards [L.turns hk e] with h ht
  intro z P hP
  let f:=φ.comp (wheel n)
  let g:=L.readRow φ
  have hg:(2:L.space k)^e ∣ g (wrap h):=by
    rw [wrap,map_sub,map_pow,map_one]
    change (2:L.space k)^e ∣ φ (wheel n (C (1+X)))^(2^h:ℕ)-1
    rwa [L.read_tame φ hφ]
  change _∣ _ - f (stamp P)
  rw [stamp,map_sum,←Equiv.sum_comp (rowsEquiv u (n+1)),Fintype.sum_prod_type,
    ←Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _=>?_
  rw [L.single_line u φ hφ (fun y=>z (j,y)) j,map_mul,map_pow]
  change (2:L.space k)^e ∣ g (stamp (fun y=>z (j,y)))*f (1+X)^(Pulse.unbeam u (n+1) j).val-
    g (P (Pulse.unbeam u (n+1) j))*f (1+X)^(Pulse.unbeam u (n+1) j).val
  rw [←sub_mul,←map_sub,←dvd_neg,←neg_mul,←map_neg,neg_sub]
  exact dvd_mul_of_dvd_left (hg.trans (map_dvd g (hP j))) _

open ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator

omit hφ in
theorem wrap_turn (h:ℕ):wrap h ∣ ReciprocalSums.DescentCohomology.Ink.turn (wrap h):=by
  refine ⟨-((↑(knot⁻¹):ReciprocalSums.DescentCohomology.Ink.Tape)^(2^h:ℕ)),?_⟩
  have hh:(1+X:ReciprocalSums.DescentCohomology.Ink.Tape)*(↑(knot⁻¹):ReciprocalSums.DescentCohomology.Ink.Tape)=1:=Units.mul_inv _
  rw [wrap,map_sub,map_pow,map_one,turn_unit,mul_neg,sub_mul,one_mul,
    ←mul_pow,hh,one_pow,neg_sub]

theorem from_sheet_flip (hk:0<k) (e:ℕ):
    ∀ᶠ h:ℕ in atTop,∀z:Address n h→O,∀P:I (n+1)→PowerSeries O,
      (∀j, wrap h ∣ P (Pulse.unbeam u (n+1) j)-stamp (fun y:I h=>z (j,y))) →
      (2:L.space k)^e ∣ (∑i,z i • L.unbeam u k h (-i))-φ (wheel n (stamp (flippedRow P))):=by
  filter_upwards [L.from_sheet u φ hφ hk e] with h hr
  intro z P hP
  rw [←Equiv.sum_comp (Equiv.neg (Address n h))]
  simp only [Equiv.neg_apply,neg_neg]
  apply hr (fun i=>z (-i)) (flippedRow P)
  intro j
  have ha:wrap h ∣ ReciprocalSums.DescentCohomology.Ink.turn (P (Pulse.unbeam u (n+1) (-j)))-
      ReciprocalSums.DescentCohomology.Ink.turn (stamp (fun y:I h=>z (-j,y))):=by
    rw [←map_sub]
    exact (wrap_turn h).trans (map_dvd ReciprocalSums.DescentCohomology.Ink.turn (hP (-j)))
  have hb:=turn_table (h:=h) (fun y=>z (-j,y))
  rw [flippedRow,show -Pulse.unbeam u (n+1) j=Pulse.unbeam u (n+1) (-j) by
    rw [Pulse.unbeam,Pulse.unbeam,mul_neg]]
  have hc:=dvd_sub ha hb
  rw [sub_sub_sub_cancel_right] at hc
  exact hc

end ReciprocalSums.DescentCohomology.Pass.Lens
end
