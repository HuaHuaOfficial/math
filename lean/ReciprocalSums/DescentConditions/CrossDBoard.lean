import ReciprocalSums.DescentConditions.CrossDNodal
import ReciprocalSums.DescentConditions.CrossDSlice
import ReciprocalSums.DescentConditions.CrossDAlign
import ReciprocalSums.PrimeSelection.CrossPPair
import ReciprocalSums.DescentCohomology.CTBoarding

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Quad)
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Dyadic CM.Return.Landing
open CM.AxisPair.Angle (address Pair layer inertia_quiet)
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.CrossDyad.Node
open ReciprocalSums.Frobenius
open ReciprocalSums.OnePlace (Digit)
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System
local notation "C" => ℂ_[2]
local notation "G" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
variable {α β:ℚ}

open CM.AxisPair.Angle (both coord₂)
open Finset
namespace Angle
variable {n h:ℕ} {δ:ℚ} {logG:Geom α β→+C}
  {b₀:Γ ℚ} {θ:AxisPair.Pulse.Test (n+1)}
  {Z:ReciprocalSums.EllipticCurves.Points ((β/α:ℚ):C)→+C}

theorem disk_raw (s:Packet α β) (d:Disk.Key α) (hd:δ≠0) (hG:Triad.Ray.Calibrated (emb b₀) δ logG)
    (hZ:ReciprocalSums.DescentCohomology.LocalTwo.Unram.NormalLog (m:=β/α) Z) (Y:ReciprocalSums.DescentCohomology.Ink.I (n+1)×ReciprocalSums.DescentCohomology.Ink.I h→Geom α β) (i:ReciprocalSums.DescentCohomology.Ink.I (n+1)×ReciprocalSums.DescentCohomology.Ink.I h)
    (hp:thin (β/α) (framed (β/α) (Disk.back β d b₀ ∘ Y) i)) :
    Z (local_view (β/α) (framed (β/α) (Disk.back β d b₀ ∘ Y) i)) =
      Tate.incl (Disk.root α)*(δ:C)*((2:C)^(n+1+2)*(logG (Y i)-logG (Y (i+halfAddress n h)))) := by
  let P:Geom α β := (2:ℕ)^(n+1+2) • (Y i-Y (i+halfAddress n h))
  have he:framed (β/α) (Disk.back β d b₀ ∘ Y) i=Disk.back β d b₀ P := by
    unfold P framed oddRow
    rw [map_nsmul,map_sub]
    rfl
  unfold thin at hp
  rw [he] at hp ⊢
  rw [←Disk.on_branch s d hd hG hZ P ⟨hp.1,hp.2.trans (by norm_num)⟩]
  unfold P
  rw [map_nsmul,map_sub,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem disk_read (s:Packet α β) (d:Disk.Key α) (hd:δ≠0) (hG:Triad.Ray.Calibrated (emb b₀) δ logG)
    (hZ:ReciprocalSums.DescentCohomology.LocalTwo.Unram.NormalLog (m:=β/α) Z) (Y:ReciprocalSums.DescentCohomology.Ink.I (n+1)×ReciprocalSums.DescentCohomology.Ink.I h→Geom α β)
    (hp:∀i,thin (β/α) (framed (β/α) (Disk.back β d b₀ ∘ Y) i))
    (ht:θ.IsPrimitive) (η:AxisPair.Pulse.Test h) :
    (2:C)^(n+1) * weighted (AxisPair.Pulse.duplex θ η) id
      (Z ∘ local_view (β/α) ∘ framed (β/α) (Disk.back β d b₀ ∘ Y)) =
    (Tate.incl (Disk.root α)*fee (n+1) δ) * weighted (AxisPair.Pulse.duplex θ η) id (logG ∘ Y) := by
  let v:=AxisPair.Pulse.duplex θ η
  let j:=halfAddress n h
  have hs : v (-j)= -1 := by
    rw [show -j=j from neg_eq_iff_add_eq_zero.mpr (half_twice n h)]
    change θ (2^n)*η 0=_
    rw [Tate.Wire.primitive_half ht,AddChar.map_zero_eq_one,mul_one]
  have hr:=relabel v id (logG ∘ Y) (Equiv.addRight j) j (fun _=>rfl)
  rw [hs] at hr
  have he:weighted v id (Z ∘ local_view (β/α) ∘ framed (β/α) (Disk.back β d b₀ ∘ Y)) =
      Tate.incl (Disk.root α)*(δ:C)*(2:C)^(n+1+2) * (weighted v id (logG ∘ Y) -
        weighted v id ((logG ∘ Y) ∘ Equiv.addRight j)) := by
    unfold weighted
    rw [←sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun i _=>?_
    simp only [Function.comp_apply,disk_raw s d hd hG hZ Y i (hp i),Equiv.coe_addRight,j]
    ring
  change (2:C)^(n+1) * weighted v _ _ = (Tate.incl (Disk.root α)*fee (n+1) δ) * weighted v _ _
  rw [he,hr,fee]
  ring

variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {p N:ℕ} {f:Form p N}
    {o:Oriented A f} {π π₀:A→+*ZMod N} {χ:Quad ℚ}
    {M:Model} {ιc:AA→+*ℂ} {w:ℤ} {z:ClassGroup A→O}
    {b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
variable {r:ℕ} [Fact r.Prime] {P:Split A r} {R:Reps A N r}
    {l:(ZMod r)ˣ→*Digit h} {a:ClassGroup A→ZMod (2^h)} {ψ:cutGroup χ→*Digit h}
    {t:cutGroup χ} {ha:α≠0} {hm:β≠0} {hl:α≠β} {e:A→+*O}

theorem Table.shifted (d:Disk.Key α)
    (T:Table o π π₀ ιc e R P ha hm hl M w z b l a ψ) (D:Fibre e o n)
    (hχ:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ) (b₀:GI) :
    Shift (branchMap hχ b₀ (both n b ψ))
      (Disk.back β d b₀ ∘ groupRow o π ιc M R P l a z α β D) := by
  let Y:=groupRow o π ιc M R P l a z α β D
  have hc:∀σ:cutGroup χ,∀i,G5.CTSk.act (stable α β) σ.val (Y i)=Y (i+(both n b ψ σ).toAdd) :=
    AxisPair.Integral.pile_equivariant (diagram α β) (both n b ψ) (coord₂ l a z)
      (raised ιc M α β 1 o π R P D) (fun σ=>Triad.Pulse.slide_high T D σ 1)
  intro σ i
  simp only [Function.comp_apply]
  rw [Disk.back_act]
  exact congrArg (Disk.back β d b₀) (hc ⟨_,cut_send hχ b₀ σ⟩ i)

private theorem deck_pile {D J:Type} [AddCommGroup D] [Fintype D] [Fintype J]
    (η:AddChar D C) (c:J→D) (Y:J→Geom α β) (Z:Geom α β→+C) :
    weighted η id (Z ∘ AxisPair.Integral.pile c Y)=weighted η c (Z ∘ Y) := by
  unfold weighted AxisPair.Integral.pile
  simp only [Function.comp_apply,id,map_sum,apply_ite Z,map_zero,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  simp

theorem Table.boarded
    (s:Packet α β) (d₀:Disk.Key α) (T:Table o π π₀ ιc e R P ha hm hl M w z b l a ψ)
    (D:Fibre e o (n+1)) (hn:n+1≤h)
    (hr:Odd r) (hs:ReciprocalSums.RayClassGroups.Signed r t ψ) (hχ:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ)
    (b₀:GI) {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k} {c:Oˣ}
    (he:∀u:ZI,ρ u=0 ↔ ‖emb b₀ (algebraMap ZI AA u)‖<1)
    (hb:∀u i,Tate.Wire.Rotor ρ u i→(b i).toAdd=c.val*log4 u)
    {ζ:PadicAlgCl 2} (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ))
    {u:ReciprocalSums.DescentCohomology.Ink.I (n+1)→Tate.U (n+1)} {g:ReciprocalSums.DescentCohomology.Ink.I (n+1)→G} (mu:High.Mark ζ u g)
    {F:G} (hF:cyclo 2 F) (hfix:F ζ=ζ)
    {v:ℕ→Unram.L} (hv:Compatible F v)
    (hZ:ReciprocalSums.DescentCohomology.LocalTwo.Unram.NormalLog (m:=β/α) Z) (hd:δ≠0) (hG:Triad.Ray.Calibrated (emb b₀) δ logG) :
    let Y:=groupRow o π ιc M R P l a z α β D
    let d:=(localShift hχ b₀ (both (n+1) b ψ) F).toAdd
    ∃x:ReciprocalSums.DescentCohomology.Ink.I (n+1)×ReciprocalSums.DescentCohomology.Ink.I h→O,
      Rebuilt (β/α) Z ((2:ℕ)^(n+1) • framed (β/α) (Disk.back β d₀ b₀ ∘ Y))
        g ζ (inertiaAddress c (n+1) h) F (v h) h d x ∧
      ∀(θ:AxisPair.Pulse.Test (n+1)) (η:AxisPair.Pulse.Test h),θ.IsPrimitive →
        (Tate.incl (Disk.root α)*fee (n+1) δ) * Triad.Pulse.bare o π ιc M R P l a z logG D θ η =
          AxisPair.Pulse.phase c (High.branch hζ) θ *
            (phase F (v h) (2^h) (AxisPair.Pulse.duplex θ η d) *
              weighted (AxisPair.Pulse.duplex θ η) id (pulse (fun i=>(x i:k₂)))) := by
  intro Y d
  have ht:∀σ∈inertia,localShift hχ b₀ ψ σ=1:=
    fun σ hσ=>inertia_quiet hr hs ⟨_,cut_send hχ b₀ σ⟩ (local_inertia b₀ hσ)
  have hy:=T.shifted d₀ D hχ b₀
  have HL:=node_marked_frame hχ b₀ he hb hζ s.node_depth hy ht
  obtain ⟨x,hx,hval⟩:=measured_shell mu hζ hZ HL hF hfix (exposed hn d)
    (shifted_frame hy F) (hv.2 h).1 (inertiaAddress c (n+1) h)
    (marked_translate hχ b₀ he hb hζ mu hy ht)
  refine ⟨x,hx,?_⟩
  intro θ η hθ
  have hw:weighted (AxisPair.Pulse.duplex θ η) id (logG ∘ Y)=
      Triad.Pulse.bare o π ιc M R P l a z logG D θ η :=
    deck_pile (AxisPair.Pulse.duplex θ η) (coord₂ l a z) (raised ιc M α β 1 o π R P D) logG
  rw [←hw,←disk_read s d₀ hd hG hZ Y HL.1 hθ η]
  exact (hval (AxisPair.Pulse.duplex θ η) (AxisPair.Pulse.coefficient c θ) (ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator.turn c θ η)).2

end Angle
end ReciprocalSums.CrossPrime.Triad
end
