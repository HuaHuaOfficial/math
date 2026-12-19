import ReciprocalSums.Analysis.Nilmanifolds.Assembly
import ReciprocalSums.Analysis.Factorization.End
namespace ReciprocalSums.SynchronizedFactors

theorem full_locked (geo : ReciprocalSums.Analysis.Nilmanifolds.Gap) (h : LockedRemaining) : ReciprocalSums.IntegerRepresentation.Full :=
  ReciprocalSums.Analysis.Nilmanifolds.full_gap geo (high_locked h)

theorem full_sync (geo : ReciprocalSums.Analysis.Nilmanifolds.Gap) (h : ReciprocalSums.Analysis.CorrelationEstimates.SyncRemaining) : ReciprocalSums.IntegerRepresentation.Full :=
  ReciprocalSums.Analysis.Nilmanifolds.full_gap geo (high_sync h)

end ReciprocalSums.SynchronizedFactors
