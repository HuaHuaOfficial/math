import ReciprocalSums.DescentCohomology.CTSlice
import ReciprocalSums.DescentCohomology.CTShore

/-!
# The local price of a primitive row, from an actual signed CM table

Work on the very same dyadic and auxiliary coordinates.  The sole scale
factor depends on the fixed dyadic level and the original rational chart.
In particular the normal-basis inverse costs no power of the auxiliary order.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.AxisPair ReciprocalSums.DescentCohomology.Ink Finset ReciprocalSums.Frobenius ReciprocalSums.Selmer
open scoped Classical
local notation "C" => ℂ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
variable {K n h:ℕ} {m ε δ:ℚ} {Z:Points (m:C)→+C} {logG:Geom m→+C}
    {a:GI} {θ:Pulse.Test (n+1)}

def fee (n:ℕ) (δ:ℚ) : C := (2:C)^n * (δ:C) * (2:C)^(n+2) * 2

theorem fee_ne {δ:ℚ} (hd:δ≠0) (n:ℕ) : fee n δ≠0 := by
  unfold fee
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero n two_ne_zero) (Rat.cast_ne_zero.mpr hd))
    (pow_ne_zero (n+2) two_ne_zero)) two_ne_zero

theorem exposed {e:ℕ} (he:e≤h) (d:I e×I h) : (2:ℕ)^h • d=0 := by
  have vanish (i:ℕ) (j:I i) : (2:ℕ)^i • j=0:=by
    rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  apply Prod.ext
  · change (2:ℕ)^h • d.1=0
    rw [show (2:ℕ)^h=2^(h-e)*2^e by rw [←pow_add,Nat.sub_add_cancel he],mul_smul,vanish,smul_zero]
  exact vanish h d.2

theorem raw_frame (s:Sample K ε m) (hd:δ≠0) (hG:Ray.Calibrated (emb a) δ logG)
    (hZ:NormalLog (m:=m) Z) (Y:I (n+1)×I h→Geom m) (i:I (n+1)×I h)
    (hp:thin m (framed m (branchAt m a ∘ Y) i)) :
    Z (local_view m (framed m (branchAt m a ∘ Y) i)) =
      (δ:C)*((2:C)^(n+1+2)*(logG (Y i)-logG (Y (i+halfAddress n h)))) := by
  let P:Geom m := (2:ℕ)^(n+1+2) • (Y i-Y (i+halfAddress n h))
  have he:framed m (branchAt m a ∘ Y) i=branchAt m a P := by
    unfold P framed oddRow
    rw [map_nsmul,map_sub]
    rfl
  unfold thin at hp
  rw [he,view_branch] at hp ⊢
  rw [←matches_ball s hd hG hZ (P:=P) ⟨hp.1,hp.2.trans (by norm_num)⟩]
  unfold P
  rw [map_nsmul,map_sub,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem read_frame (s:Sample K ε m) (hd:δ≠0) (hG:Ray.Calibrated (emb a) δ logG)
    (hZ:NormalLog (m:=m) Z) (Y:I (n+1)×I h→Geom m)
    (hp:∀i,thin m (framed m (branchAt m a ∘ Y) i))
    (ht:θ.IsPrimitive) (η:Pulse.Test h) :
    (2:C)^(n+1) * weighted (Pulse.duplex θ η) id
      (Z ∘ local_view m ∘ framed m (branchAt m a ∘ Y)) =
    fee (n+1) δ * weighted (Pulse.duplex θ η) id (logG ∘ Y) := by
  let v:=Pulse.duplex θ η
  let j:=halfAddress n h
  have hs : v (-j)= -1 := by
    rw [show -j=j from neg_eq_iff_add_eq_zero.mpr (half_twice n h)]
    change θ (2^n)*η 0=_
    rw [Tate.Wire.primitive_half ht,AddChar.map_zero_eq_one,mul_one]
  have hr:=relabel v id (logG ∘ Y) (Equiv.addRight j) j (fun _=>rfl)
  rw [hs] at hr
  have he:weighted v id (Z ∘ local_view m ∘ framed m (branchAt m a ∘ Y)) =
      (δ:C)*(2:C)^(n+1+2) * (weighted v id (logG ∘ Y) -
        weighted v id ((logG ∘ Y) ∘ Equiv.addRight j)) := by
    unfold weighted
    rw [←sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun i _=>?_
    simp only [Function.comp_apply,raw_frame s hd hG hZ Y i (hp i),Equiv.coe_addRight,j]
    ring
  change (2:C)^(n+1) * weighted v _ _ = fee (n+1) δ * weighted v _ _
  rw [he,hr,fee]
  ring

theorem turn (c:Oˣ) (θ:Pulse.Test n) (η:Pulse.Test h) (t:I n) :
    Pulse.coefficient c θ t=Pulse.duplex θ η (-inertiaAddress c n h t) := by
  have ht:=Pulse.coefficient_apply c θ (-t)
  rw [neg_neg] at ht
  rw [ht]
  change θ (CM.Dyadic.red n c.val * -t)=θ (-(CM.Dyadic.red n c.val*t))*η (-0)
  rw [neg_zero,AddChar.map_zero_eq_one,mul_one,mul_neg]

end ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator

namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Angle
open Velu Return Return.Landing QSeries ReciprocalSums.OnePlace
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.QuadraticOrders ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram
open ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator ReciprocalSums.DescentCohomology.Ink
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System
local notation "C" => ℂ_[2]
local notation "k₂" => ℚ_[2]
local notation "G" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {p N n h K:ℕ} {f:Form p N}
    {o:Oriented A f} {π π₀:A→+*ZMod N} {χ:Quad ℚ}
    {M:Model} {ιc:AA→+*ℂ} {m ε δ:ℚ} {w:ℤ} {z:ClassGroup A→O}
    {b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
variable {r:ℕ} [Fact r.Prime] {P:Split A r} {R:Reps A N r}
    {l:(ZMod r)ˣ→*Digit h} {a:ClassGroup A→ZMod (2^h)} {ψ:cutGroup χ→*Digit h}
    {t:cutGroup χ} {hm:m≠0} {hl:m≠1} {e:A→+*O}
    {Z:Points (m:C)→+C} {logG:Geom m→+C}

abbrev groupRow (o:Oriented A f) (π:A→+*ZMod N) (ιc:AA→+*ℂ)
    (M:Model) (R:Reps A N r) (P:Split A r)
    (l:(ZMod r)ˣ→*Digit h) (a:ClassGroup A→I h) (z:ClassGroup A→O)
    (m:ℚ) (D:Fibre e o n) : I n×I h→Geom m :=
  Integral.pile (coord₂ l a z) (raised ιc M m 1 o π R P D)

theorem Table.shifted
    (T:Table o π π₀ ιc e R P hm hl M w z b l a ψ) (D:Fibre e o n)
    (hχ:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ) (b₀:GI) :
    Shift (branchMap hχ b₀ (both n b ψ))
      (branchAt m b₀ ∘ groupRow o π ιc M R P l a z m D) := by
  let Y:=groupRow o π ιc M R P l a z m D
  have hc:∀σ:cutGroup χ,∀i,act m σ.val (Y i)=Y (i+(both n b ψ σ).toAdd) :=
    Integral.pile_equivariant (ordinary m) (both n b ψ) (coord₂ l a z)
      (raised ιc M m 1 o π R P D) (fun σ=>Pulse.slide_high T D σ 1)
  intro σ i
  exact (branch_move b₀ σ (Y i)).symm.trans
    (congrArg (branchAt m b₀) (hc ⟨_,cut_send hχ b₀ σ⟩ i))

theorem Table.boarded
    (s:Sample K ε m) (T:Table o π π₀ ιc e R P hm hl M w z b l a ψ)
    (D:Fibre e o (n+1)) (hn:n+1≤h)
    (hr:Odd r) (hs:ReciprocalSums.RayClassGroups.Signed r t ψ) (hχ:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ)
    (b₀:GI) {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k} {c:Oˣ}
    (he:∀u:ZI,ρ u=0 ↔ ‖emb b₀ (algebraMap ZI AA u)‖<1)
    (hb:∀u i,Tate.Wire.Rotor ρ u i→(b i).toAdd=c.val*log4 u)
    {ζ:PadicAlgCl 2} (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ))
    {u:I (n+1)→Tate.U (n+1)} {g:I (n+1)→G} (mu:High.Mark ζ u g)
    {F:G} (hF:cyclo 2 F) (hfix:F ζ=ζ)
    {v:ℕ→Unram.L} (hv:Compatible F v)
    (hZ:NormalLog (m:=m) Z) (hd:δ≠0) (hG:Ray.Calibrated (emb b₀) δ logG) :
    let Y:=groupRow o π ιc M R P l a z m D
    let d:=(localShift hχ b₀ (both (n+1) b ψ) F).toAdd
    ∃x:I (n+1)×I h→O,
      Rebuilt m Z ((2:ℕ)^(n+1) • framed m (branchAt m b₀ ∘ Y))
        g ζ (inertiaAddress c (n+1) h) F (v h) h d x ∧
      ∀(θ:Pulse.Test (n+1)) (η:Pulse.Test h),θ.IsPrimitive →
        fee (n+1) δ * Pulse.bare o π ιc M R P l a z logG D θ η =
          Pulse.phase c (High.branch hζ) θ *
            (phase F (v h) (2^h) (Pulse.duplex θ η d) *
              weighted (Pulse.duplex θ η) id (pulse (fun i=>(x i:k₂)))) := by
  intro Y d
  have ht:∀σ∈inertia,localShift hχ b₀ ψ σ=1:=
    fun σ hσ=>inertia_quiet hr hs ⟨_,cut_send hχ b₀ σ⟩ (local_inertia b₀ hσ)
  have hy:=T.shifted D hχ b₀
  have HL:=marked_frame hχ b₀ he hb hζ s hy ht
  obtain ⟨x,hx,hval⟩:=measured_shell mu hζ hZ HL hF hfix (exposed hn d)
    (shifted_frame hy F) (hv.2 h).1 (inertiaAddress c (n+1) h)
    (marked_translate hχ b₀ he hb hζ mu hy ht)
  refine ⟨x,hx,?_⟩
  intro θ η hθ
  have hw:weighted (Pulse.duplex θ η) id (logG ∘ Y)=
      Pulse.bare o π ιc M R P l a z logG D θ η :=
    through_pile (Pulse.duplex θ η) (coord₂ l a z) (raised ιc M m 1 o π R P D) logG
  rw [←hw,←read_frame s hd hG hZ Y HL.1 hθ η]
  exact (hval (Pulse.duplex θ η) (Pulse.coefficient c θ) (ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator.turn c θ η)).2

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Angle
end
