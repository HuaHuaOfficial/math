import ReciprocalSums.DescentConditions.CrossDBill
import ReciprocalSums.DescentConditions.CrossDCore
import ReciprocalSums.DescentCohomology.CTOverhead

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ReciprocalSums.CrossDyad.Node
open ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.Bank ReciprocalSums.DescentCohomology.Bank.FiniteRow
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver Tube ReciprocalSums.Selmer ReciprocalSums.Frobenius
open scoped Classical
local notation "C" => ℂ_[2]
local notation "k" => ℚ_[2]
local notation "G" => Γ ℚ_[2]
variable {m ε:ℚ} {K h n e:ℕ} {g:G}
variable {t:G→*Multiplicative (Index h)} {d:Index h→Geom (m:k)}

def four (a:Index h) (w:Index h→Geom (m:k)) : Index h→Geom (m:k) :=
  ((16:ℕ)*price (grade m)) • (w+w-pull (-a) w)

theorem four_mark (hc:Shift t ((2:ℕ)^e • d)) (g:G) :
    (2:ℕ)^e • four (t g).toAdd d=markP g ∘ ((2:ℕ)^e • d):=by
  unfold four
  rw [smul_comm ((2:ℕ)^e) ((16:ℕ)*price (grade m)),smul_sub,smul_add,←map_nsmul]
  funext i
  let w:=(2:ℕ)^e • d
  change ((16:ℕ)*price (grade m)) • (w i+w i-w (i-(-(t g).toAdd)))=
    ((16:ℕ)*price (grade m)) • (w i+w i-act (m:k) g (w i))
  have he:∀i,act (m:k) g (w i)=w (i+(t g).toAdd):=hc g
  rw [he,sub_neg_eq_add]

theorem four_paid (hg:cyclo 2 g) (hi:∀σ∈inertia,t σ=1)
    (hc:Shift t ((2:ℕ)^e • d)) :
    four (t g).toAdd d∈node_paid m (clock t) h e:=by
  constructor
  · apply (scaled t _ _).mp
    rw [four_mark hc]
    exact shift_markP g hc
  · intro _ s i
    rw [←Pi.smul_apply,four_mark hc]
    apply small_markP s hg
    intro σ hσ
    rw [hc,hi σ hσ]
    simp

theorem turned (hh:e+(n+1)≤h) (hc:Shift t ((2:ℕ)^e • d))
    (ih:∀{w:Index h→Geom (m:k)}, Shift t ((2:ℕ)^e • w) →
      (2:ℕ)^(4*n) • paint (m:k) (clock t) h n w∈Core m (clock t) h n e)
    (a:Index h) :
    (2:ℕ)^(4*n) • paint (m:k) (clock t) h (n+1) (pull a d-d)∈
      Core m (clock t) h (n+1) e:=by
  rw [←ZMod.natCast_zmod_val a]
  induction a.val with
  | zero =>
    have hu:pull (0:Index h) d=d:=by
      funext i
      change d (i-0)=d i
      rw [sub_zero]
    rw [Nat.cast_zero,hu,sub_self,map_zero,smul_zero]
    exact AddSubgroup.zero_mem _
  | succ u hu =>
    have he:pull ((u+1:ℕ):Index h) d-d=diff (pull (u:Index h) d)+(pull (u:Index h) d-d):=by
      unfold diff
      rw [sub_add_sub_cancel]
      congr 1
      funext i
      change d (i-((u+1:ℕ):Index h))=d (i-1-(u:Index h))
      rw [Nat.cast_add,Nat.cast_one,add_comm (u:Index h),sub_add_eq_sub_sub]
    have hx:=shift_pull hc (u:Index h)
    rw [he,map_add,smul_add,paint_diff hh ((scaled t _ _).mp hx)]
    exact AddSubgroup.add_mem _ (Core.rise m (clock t) hh (ih hx)) hu

theorem overhead (hg:cyclo 2 g) (hi:∀σ∈inertia,t σ=1)
    (hh:e+n≤h) (hc:Shift t ((2:ℕ)^e • d)) :
    (2:ℕ)^(4*n) • paint (m:k) (clock t) h n d∈Core m (clock t) h n e:=by
  induction n generalizing d with
  | zero =>
    have he:paint (m:k) (clock t) h 0 d=0:=by
      funext σ j
      exact read_limit _ (Nat.zero_le j)
    rw [he,smul_zero]
    exact AddSubgroup.zero_mem _
  | succ n ih =>
    let P:=paint (m:k) (clock t) h (n+1)
    let N:=Core m (clock t) h (n+1) e
    let a:=(t g).toAdd
    have ht:=turned hh hc (fun {_} hx=>ih (by omega) hx)
    have hp:P (four a d)∈N:=⟨four a d,four_paid hg hi hc,rfl⟩
    have hs:(2:ℕ)^(4*n) • P (four a d)∈N:=N.nsmul_mem hp _
    have hv:(2:ℕ)^(4*n) • P (pull (-a) d-d)∈N:=ht _
    have hw:four a d=((16:ℕ)*price (grade m)) • (d-(pull (-a) d-d)):=by
      unfold four
      congr 1
      abel
    rw [hw,map_nsmul,map_sub,smul_comm ((2:ℕ)^(4*n)) ((16:ℕ)*price (grade m)),smul_sub,smul_sub] at hs
    have hb:=N.add_mem hs (N.nsmul_mem hv ((16:ℕ)*price (grade m)))
    rw [sub_add_cancel] at hb
    obtain ⟨r,s,hr⟩:=price_bezout (grade m) e
    have hk:(2:ℕ)^e • P d=0:=by
      funext σ
      change (2:ℕ)^e • read (n+1) (FiniteRow.charge (m:k) (clock t) h σ d)=0
      have H:(2:ℕ)^e • FiniteRow.charge (m:k) (clock t) h σ d=0:=
        funext (((scaled t d (2^e)).mp hc) σ)
      rw [←map_nsmul,H,map_zero]
    have hk':(2:ℕ)^e • ((2:ℕ)^(4*n) • P d)=0:=by rw [smul_comm,hk,smul_zero]
    have hf:=N.nsmul_mem hb r
    rw [price_remove hr hk'] at hf
    rw [show 4*(n+1)=4*n+4 by omega,pow_add,mul_smul,smul_comm]
    exact hf

variable {t':G→*Multiplicative (Index h)} {Z:Points (m:C)→+C}
variable {V:Index h→Geom (m:k)} {x:L} {c:Index h→k}

theorem counter_bill (hu:∀σ,t' σ=(t σ)⁻¹)
    (hb:SplitBill (m:=m) g x h t Z V c) :
    SplitBill (m:=m) g x h t' Z (fun i=>V (-i)) (fun i=>c (-i)):=by
  intro i
  rw [hu]
  change toC (weave g x (2^h) (-(t g).toAdd) (fun j=>c (-j)) i)=_
  rw [counter_weave]
  exact hb (-i)

theorem counter_paid (hg:cyclo 2 g) (hi:∀σ∈inertia,t σ=1)
    (hu:∀σ,t' σ=(t σ)⁻¹) (hs:Shift t V)
    (hd:(2:ℕ)^e • d=markP g ∘ (fun i=>V (-i))) :
    d∈node_paid m (clock t') h e:=by
  constructor
  · apply (scaled t' _ _).mp
    rw [hd]
    exact shift_markP g (counter_shift hu hs)
  · intro _ s i
    rw [←Pi.smul_apply,hd]
    apply small_markP s hg
    intro σ hσ
    rw [hs,hi σ hσ]
    simp


end ReciprocalSums.CrossDyad.Node
end
