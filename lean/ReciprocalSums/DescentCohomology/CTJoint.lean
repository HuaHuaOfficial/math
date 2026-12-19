import ReciprocalSums.DescentCohomology.CTPhase
import ReciprocalSums.DescentCohomology.CTFrequency
import ReciprocalSums.CMForms.CMPulseMaster

/-!
# Unramified normal-row coordinates yield a paired integral identity

The signed translation can have arbitrarily small order. The same
generator, coordinate choice and place are used in both directions.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.DescentCohomology.Ink
open ReciprocalSums.Selmer CM.AxisPair ReciprocalSums.Frobenius Finset
open scoped Classical
local notation "C" => ℂ_[2]
local notation "k" => ℚ_[2]
local notation "A" => PadicAlgCl 2
local notation "G" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
variable {g:G} {m ε δ:ℚ} {K:ℕ} {χ:Quad ℚ}
variable {v:ℕ→L} {r:ℕ→ℕ→k} {h:ℕ}

theorem incl_scalar (x:O) : CM.Tate.incl x=toC (algebraMap k L (x:k)) := by
  change algebraMap k C (x:k)=algebraMap A C (algebraMap k A (x:k))
  exact IsScalarTower.algebraMap_apply k A C _

def transport (d:I h) (i:I h) : O := (table d i:O)

theorem transport_total (d:I h) : (∑i:I h,transport d i)=16 := by
  unfold transport
  rw [←Int.cast_sum,table_sum]
  norm_num

theorem transport_spec (d:I h) (η:AddChar (I h) C) :
    hear CM.Tate.incl η (transport d)=4*euler (η (-d)) := by
  have ht (x:I h) : η x * (table d x:C) =
      ((if x=0 then η x*8 else 0)+(if x= -d then η x*4 else 0)+
        (if x= -(d+d) then η x*4 else 0)) := by
    unfold table
    split_ifs <;> norm_num <;> ring
  simp only [hear,transport,map_intCast,ht,sum_add_distrib,
    sum_ite_eq',mem_univ,ite_true,AddChar.map_zero_eq_one]
  rw [neg_add,AddChar.map_add_eq_mul,euler]
  ring

def Corrects.entry (e:Corrects g v r) (n j:ℕ) : O := ⟨r n j,e.integral n j⟩

def Corrects.adjust (e:Corrects g v r) (d:I h) : I h→O :=
  echo h (2^h) d (e.entry h)

theorem Corrects.adjust_top (e:Corrects g v r) (d:I h) :
    (∑i,e.adjust d i)=1 := by
  rw [adjust,echo_total (2^h) d (e.entry h)]
  apply PadicInt.ext
  rw [PadicInt.coe_sum,PadicInt.coe_one]
  exact e.center _

theorem Corrects.adjust_spec (e:Corrects g v r) (d:I h) (η:AddChar (I h) C) :
    hear CM.Tate.incl η (e.adjust d)=
      phase g (v h) (2^h) (η⁻¹ d)*phase g (v h) (2^h) (η d) := by
  have hz:(η d)^(2^h:ℕ)=1:=by
    rw [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,
        AddChar.map_zero_eq_one]
  rw [adjust,hear_echo CM.Tate.incl η (2^h) d (e.entry h),AddChar.inv_apply',←(e.tested h _ hz (char_finite η d).2).1]
  simp only [sampleRing,incl_scalar]
  rfl

variable {Z:Points (m:C)→+C} {logG:Geom m→+C}
variable {u:cutGroup χ→*Multiplicative (I h)} {Y:I h→Geom m}

theorem clear_rat (δ:ℚ) :
    CM.Tate.incl (δ.den:O)*(δ:C)=CM.Tate.incl (δ.num:O) := by
  rw [map_natCast,map_intCast,Rat.cast_def,mul_div_cancel₀]
  exact_mod_cast δ.den_ne_zero

theorem paid (s:Sample K ε m) (hχ:Splits χ) (a:GI) (hg:cyclo 2 g)
    (hv:Compatible g v) (hr:Corrects g v r)
    (hZ:NormalLog (m:=m) Z) (hδ:δ≠0) (hG:Ray.Calibrated (emb a) δ logG)
    (hY:∀w:cutGroup χ,∀i,act m w.val (Y i)=Y (i+(u w).toAdd))
    (hu:∀w:cutGroup χ,AtInertia 2 w.val→u w=1)
    {wave:I h→O} (hw:∀η,hear CM.Tate.incl η wave=
      weighted η id (logG ∘ Y)*weighted η⁻¹ id (logG ∘ Y)) :
    let d:=(localShift hχ a u g).toAdd
    ∃c:I h→O, (∀i,‖c i‖≤1/2) ∧
      Billed (m:=m) g (v h) h (branchMap hχ a u) Z (branchAt m a ∘ Y) (fun i=>(c i:k)) ∧
      FinitePair (δ.den:O) (δ.num:O) (hr.adjust d) (transport d) c wave := by
  intro d
  have hd:(2:ℕ)^h•d=0:=by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  obtain ⟨c,hc,he,hf⟩:=billed_leaf s hχ a hg h (hv.2 h).1 hd hZ hδ hG hY hu
  let f:I h→O:=fun i=>⟨c i,(hc i).trans (by norm_num)⟩
  have hs (η:AddChar (I h) C) : hear CM.Tate.incl η f=weighted η id (pulse c) := by
    simp only [hear,weighted,id_eq,incl_scalar,pulse]
    rfl
  refine ⟨f,fun i=>(PadicInt.norm_coe (f i)).symm.le.trans (hc i),he,?_⟩
  refine obtain_pair (δ:C) (fun η=>phase g (v h) (2^h) (η d))
    (fun η=>weighted η id (logG ∘ Y)) (clear_rat δ)
    (hr.adjust_top d) (transport_total d) (hr.adjust_spec d) ?_ hw
  intro η
  rw [hs,transport_spec]
  exact (hf η).2.2

end ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
end

/-!
# Specializing the actual signed table at the unramified center

This takes the original calibrated reader, at the same 2-adic
embedding as the logarithmic row, and the *bare* new trace, not
the derivative multiplied by the auxiliary integer.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Angle
open Velu Return Return.Landing QSeries ReciprocalSums.OnePlace
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.QuadraticOrders ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System

local notation "C" => ℂ_[2]
local notation "G" => Γ ℚ_[2]

variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] {p N:ℕ} [NeZero N] [Fact p.Prime] {f:Form p N}
    {o:Oriented A f} {π π₀:A→+*ZMod N} {χ:Quad ℚ}
    {M:Model} {ιc:AA→+*ℂ} {m:ℚ} {w:ℤ} {z:ClassGroup A→ℤ_[2]}
    {b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
variable {r h:ℕ} [Fact r.Prime] {P:Split A r} {R:Reps A N r}
    {lg₀:(ZMod r)ˣ→*Digit h} {a:ClassGroup A→ZMod (2^h)} {ρ:cutGroup χ→*Digit h}
    {t:cutGroup χ} {hm:m≠0} {hl:m≠1} {e:A→+*ℤ_[2]}


open ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
local notation "O" => ℤ_[2]

omit [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
  [Module.Finite ℤ A] [NeZero N] [Fact p.Prime] in
theorem Table.bare_translated
    (T:Table o π π₀ ιc e R P hm hl M w z b lg₀ a ρ) :
    ∀g:cutGroup χ,∃τ:Equiv.Perm (Pair A r),∀i,
      address lg₀ a (τ i)=address lg₀ a i+(ρ g).toAdd ∧
      act m g.val (pay ιc M m 1 o π₀ R P i)=pay ιc M m 1 o π₀ R P (τ i) := by
  intro g
  obtain ⟨τ,hτ⟩:=T.centerMark g
  refine ⟨τ,fun i=>⟨(hτ i).1,?_⟩⟩
  change actHom m g.val ((1:ℤ) • read ιc M m (point π₀ o (layer R P i))) =
    (1:ℤ) • read ιc M m (point π₀ o (layer R P (τ i)))
  rw [map_zsmul]
  exact congrArg ((1:ℤ) • ·) (move_value M m (g:=g.val)
    (P:=point π₀ o (layer R P i)) (Q:=point π₀ o (layer R P (τ i))) (hτ i).2)


variable {K:ℕ} {ε δ:ℚ} {logG:Geom m→+C}

omit [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
  [Module.Finite ℤ A] [NeZero N] [Fact p.Prime] in
theorem Table.joint (s:Sample K ε m)
    (T:Table o π π₀ ιc e R P hm hl M w z b lg₀ a ρ)
    (hr:Odd r) (hs:ReciprocalSums.RayClassGroups.Signed r t ρ) (hχ:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ)
    (b₀:Γ ℚ) {g:G} (hg:cyclo 2 g)
    {v:ℕ→Unram.L} {u:ℕ→ℕ→ℚ_[2]} (hv:Compatible g v) (he:Corrects g v u)
    {Z:Points (m:C)→+C} (hZ:NormalLog (m:=m) Z)
    (hd:δ≠0) (hG:Ray.Calibrated (emb b₀) δ logG)
    {k q:ℕ} {Y:∀n,Pulse.Test n→Pulse.Test h→C}
    (raw:Pulse.FiniteSheet k q h (Pulse.centralProduct (Pulse.bare0 o π₀ ιc M R P lg₀ a logG)) Y) :
    let V:=Integral.pile (address lg₀ a) (pay ιc M m 1 o π₀ R P)
    let d:=(localShift hχ b₀ ρ g).toAdd
    ∃W:Sheet O, SheetAt k q h (Pulse.centralProduct (Pulse.bare0 o π₀ ιc M R P lg₀ a logG)) Y W ∧
      ∃c wave:I h→O, (∀i,‖c i‖≤1/2) ∧
      Billed (m:=m) g (v h) h (branchMap hχ b₀ ρ) Z (branchAt m b₀ ∘ V) (fun i=>(c i:ℚ_[2])) ∧
      PowerSeries.constantCoeff W=stamp wave ∧
      FinitePair (δ.den:O) (δ.num:O) (he.adjust d) (transport d) c wave := by
  intro V d
  obtain ⟨W,hW⟩:=finite_sheet raw
  obtain ⟨wave,hx,hf⟩:=hW.base
  have hc:∀w:cutGroup χ,∀i,act m w.val (V i)=V (i+(ρ w).toAdd) :=
    Integral.pile_equivariant (ordinary m) ρ (address lg₀ a) (pay ιc M m 1 o π₀ R P) T.bare_translated
  have hw:∀η,hear Tate.incl η wave=
      weighted η id (logG ∘ V)*weighted η⁻¹ id (logG ∘ V) := by
    intro η
    unfold V
    rw [through_pile,through_pile]
    exact hf η
  obtain ⟨c,hn,hc',hf'⟩:=paid s hχ b₀ hg hv he hZ hd hG hc (inertia_quiet hr hs) hw
  exact ⟨W,hW,c,wave,hn,hc',hx,hf'⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Angle
end
