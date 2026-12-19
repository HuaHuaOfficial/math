import ReciprocalSums.ModularForms.CrossHPen
import ReciprocalSums.Descent.SplitPrimes.Edge

/-! The same marked Euler coefficient and the actual old edge. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Dyadic
open CM.AxisPair.Ray (Law)
open CM.Return.Landing (Model newZ)
open ReciprocalSums.Selmer (Quad Cuts)
open ReciprocalSums.Frobenius (AA AbsoluteFrob)
open NumberField
open scoped Classical TensorProduct nonZeroDivisors

open Filter IsUltrametricDist CM.AxisPair CM.QSeries.Jet CM.Return CM.Velu
open CM.AxisPair.Ray (Pen Row corr corr_sign sum_below gram raw_pen jCell jInv j_move Moving peg_eq)
open scoped Topology
namespace Ray
local notation "K₂" => ℂ_[2]
variable {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {p N n q:ℕ} [NeZero N] [Fact p.Prime] {f:Form p N}
    {o:Oriented (𝓞 W) f} {π:(𝓞 W)→+*ZMod N} {χ:Quad ℚ} {α β δ:ℚ}
    {a:ClassGroup (𝓞 W)→ℤ_[2]} {ιc:AA→+*ℂ} {P:Reps (𝓞 W) N q}
    {σ:ℂ→+*K₂} {v:cutGroup χ→ℤ_[2]} {G:Geom α β→+K₂}
    {b:ℕ→ℤ_[2]} {τ:ℕ→CM.Disk (𝓞 W) (n+1)≃CM.Disk (𝓞 W) (n+1)}

def OldEdge (c:ℕ) (a:ClassGroup (𝓞 W)→ℤ_[2]) (G:Geom α β→+K₂)
    (Y:CM.Disk (𝓞 W) (n+1)→Geom α β) : Prop :=
  ∃ z : M (n+1)→ℤ_[2],
    ReciprocalSums.EllipticCurves.Horizontal.edgeOrder (∑ i ∈ Finset.range (2^n),
      PowerSeries.C (z (i:M (n+1))) * (1+PowerSeries.X)^i) = ↑(2*c) ∧
    ∀ (η:AddChar (ZMod (2^(n+1))) K₂) (ζ:AddChar (R (n+1)) K₂),
      η.IsPrimitive → ζ.IsPrimitive → paired η ζ a G Y =
      ∑i∈Finset.range (2^n), η (i:M (n+1)) * incl (z (i:M (n+1)))

theorem old_edge (S:DyadicAt p π) (ho:p%8=7) (hd:2∣N)
    (hu:∀x:𝓞 W,IsUnit x→x=1∨x= -1)
    (hχ:Cuts (-(p:ℚ)) χ) (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))))
    (h:∀g,Law ιc o S.e π P a g (v g))
    (hσ:∀x,σ (o.i x)=incl (S.e x)) (D:Fibre S.e o (n+1))
    (hb:∀r∈tame N, b r≠0) (ht:∀r∈tame N,∀j,coord a (τ r j)=coord a j+red (n+1) (b r))
    (hk:2*charge b (tame N).toList<2^n)
    (U:Return.Landing.Model) (hc:Calibrated (σ.comp ιc) δ G)
    (hhalf:∀j,Triad.read ιc U α β (D.genuine π P (twin n j))= -Triad.read ιc U α β (D.genuine π P j))
    (hread:∀j,‖onDisk τ (Return.picked σ ∘ D.genuine π P) j (tree (tame N).toList) -
      Triad.tag (σ.comp ιc) (δ:K₂) (Triad.read ιc U α β (D.genuine π P j))‖≤2/3) :
    OldEdge (charge b (tame N).toList) a G (Triad.read ιc U α β ∘ D.genuine π P) := by
  let ρ:=σ.comp ιc
  let V:=Return.picked σ ∘ D.genuine π P
  let Y:=Triad.read ιc U α β ∘ D.genuine π P
  let Z:=G ∘ Y
  let A:=sieve τ (eisA K₂) (eisB K₂) V (tame N).toList
  let T:=groupAt a (sieve τ (eisA K₂) (eisB K₂)
    (etaSum S o P (eisLog σ)) (tame N).toList)
  let B:=oddPart (groupAt a A)
  let f₀:=fun g=>red (n+1) (v g)
  obtain ⟨r,d,hp,_⟩ := raw_pen S ho hd hu hχ hs h hσ D
  have hmove : ∀g:cutGroup χ,Shift (coord a) Y g (f₀ g) :=
    fun g=>law_shift (h g) U α β D
  have hi (j:CM.Disk (𝓞 W) (n+1)) : ‖V j‖≤1 := (crossed o S hσ ho hd D P j).1.le
  have htag (j:CM.Disk (𝓞 W) (n+1)) : ‖Triad.tag ρ (δ:K₂) (Y j)‖≤1 := by
    have htest := sub_norm_le (disk_bdd τ _ hi j (tree (tame N).toList))
      ((hread j).trans (by norm_num : (2:ℝ)/3≤1))
    rwa [sub_sub_cancel] at htest
  have hz : ReverseSign (groupAt a Z) := by
    have he : halfRow Z=Z := by
      funext j
      simp only [halfRow,Z,Y,Function.comp_apply,hhalf,map_neg]
      ring
    have he' : oddPart (groupAt a Z)=groupAt a Z := by rw [←half_eq,he]
    intro t
    have hu' := congrFun he' t
    rw [oddPart] at hu'
    linear_combination -2*hu'
  have hr : Row ρ f₀ B := by
    have hm : Moving f₀ (jCell ιc π D P a) := fun g t=>j_move (h g) D t
    have he : ρ ∘ jCell ιc π D P a=groupAt a V := by
      have h₀ (u:CM.Disk (𝓞 W) (n+1)) : ρ (jInv ιc π D P u)=V u := by
        rw [show ρ=σ.comp ιc from rfl,RingHom.comp_apply,jInv,map_inv₀,
          Distinguish.coordinate S ho hd,inv_inv]
        rfl
      funext t
      simp only [Function.comp_apply,groupAt,jCell,map_sum,apply_ite,map_zero,h₀]
    obtain ⟨y,hy,hye⟩ := hm.passed he (tame N).toList
      (τ:=τ) (b:=b) (fun r hr=>ht r (Finset.mem_toList.mp hr))
    have hf := hy.peg.row ρ
    rw [peg_eq,hye] at hf
    exact hf
  obtain ⟨hcut,hclose,hV⟩ := residues a S o hσ P hd ho hu D hb ht
  have hB : Bdd B := by
    have h₁ : Bdd T := (exact_cut a S o hσ P hd ho hu n hb ht).2.1
    intro t
    have hh := sub_norm_le (h₁ t) ((hclose t).trans (by norm_num:(1:ℝ)/2≤1))
    rwa [sub_sub_cancel] at hh
  have hrev : ReverseSign B := by
    intro t
    dsimp only [B,oddPart]
    rw [add_assoc,twoHalf,add_zero]
    ring
  have he (j:CM.Disk (𝓞 W) (n+1)) : ‖A j-Z j‖≤2/3 := by
    have hi' := disk_tree τ _ hi (tame N).toList
      (fun _ h => tame_odd (Finset.mem_toList.mp h)) j
    rw [norm_sub_rev] at hi'
    have hg := (hc _ (htag j)).2
    rw [norm_sub_rev] at hg
    have ha := add_norm_le (add_norm_le (hi'.trans (by norm_num:(1:ℝ)/2≤2/3)) (hread j))
      (hg.trans (by norm_num:(1:ℝ)/2≤2/3))
    rw [sub_add_sub_cancel] at ha
    change ‖A j - Triad.tag ρ (δ:K₂) (Y j) + (Triad.tag ρ (δ:K₂) (Y j) - Z j)‖≤2/3 at ha
    rwa [sub_add_sub_cancel] at ha
  have hlink (t:M (n+1)) : ‖B t - groupAt a Z t‖≤2/3 := by
    have hv : ‖B t-groupAt a A t‖≤1/2 := (hclose.symm.trans hV) t
    rw [←sub_add_sub_cancel (B t) (groupAt a A t) (groupAt a Z t)]
    exact add_norm_le (hv.trans (by norm_num:(1:ℝ)/2≤2/3))
      (grouped a (by norm_num:(0:ℝ)≤2/3) he t)
  have h₁ := d.copied hp hr (hc.row hmove htag) hrev hz hk hB hcut hlink
  obtain ⟨z,ha,hg,hf⟩ := pen_primitive d hp hc hmove htag hz h₁ hk
  exact ⟨z,Tate.Orbit.edge_cut z ha hg hk,hf⟩

end Ray
end ReciprocalSums.CrossPrime.Triad
