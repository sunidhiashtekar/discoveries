import Repeated1_64
import Repeated65_128
import Repeated129_192
import Repeated193_256
import Repeated257_320
import Repeated321_384
import Repeated385_448
import Repeated449_512
import Repeated513_576
import Repeated577_640
import Repeated641_704
import Repeated705_768
import Repeated769_832
import Repeated833_896
import Repeated897_960
import Repeated961_1024
import Repeated1025_1088
import Repeated1089_1152
import Repeated1153_1216
import Repeated1217_1280
import Repeated1281_1344
import Repeated1345_1408
import Repeated1409_1472
import Repeated1473_1536
import Repeated1537_1600
import Repeated1601_1664
import Repeated1665_1728
import Repeated1729_1792
import Repeated1793_1856
import Repeated1857_1920
import Repeated1921_1984
import Repeated1985_2048
import Repeated2049_2112
import Repeated2113_2176
import Repeated2177_2240
import Repeated2241_2304
import Repeated2305_2325
namespace TotientCounterexample
theorem repeated_complete :
    ∀ t q : ℕ, q.Prime → 10000 < q → q ∣ t → ¬Witness (t*q) := by
  apply repeated_from_rows
  intro s lo hi
  by_cases h64 : s ≤ 64
  · exact TotientCounterexample.RepeatedRange_1_64.range1_64 s (by omega) h64
  by_cases h128 : s ≤ 128
  · exact TotientCounterexample.RepeatedRange_65_128.range65_128 s (by omega) h128
  by_cases h192 : s ≤ 192
  · exact TotientCounterexample.RepeatedRange_129_192.range129_192 s (by omega) h192
  by_cases h256 : s ≤ 256
  · exact TotientCounterexample.RepeatedRange_193_256.range193_256 s (by omega) h256
  by_cases h320 : s ≤ 320
  · exact TotientCounterexample.RepeatedRange_257_320.range257_320 s (by omega) h320
  by_cases h384 : s ≤ 384
  · exact TotientCounterexample.RepeatedRange_321_384.range321_384 s (by omega) h384
  by_cases h448 : s ≤ 448
  · exact TotientCounterexample.RepeatedRange_385_448.range385_448 s (by omega) h448
  by_cases h512 : s ≤ 512
  · exact TotientCounterexample.RepeatedRange_449_512.range449_512 s (by omega) h512
  by_cases h576 : s ≤ 576
  · exact TotientCounterexample.RepeatedRange_513_576.range513_576 s (by omega) h576
  by_cases h640 : s ≤ 640
  · exact TotientCounterexample.RepeatedRange_577_640.range577_640 s (by omega) h640
  by_cases h704 : s ≤ 704
  · exact TotientCounterexample.RepeatedRange_641_704.range641_704 s (by omega) h704
  by_cases h768 : s ≤ 768
  · exact TotientCounterexample.RepeatedRange_705_768.range705_768 s (by omega) h768
  by_cases h832 : s ≤ 832
  · exact TotientCounterexample.RepeatedRange_769_832.range769_832 s (by omega) h832
  by_cases h896 : s ≤ 896
  · exact TotientCounterexample.RepeatedRange_833_896.range833_896 s (by omega) h896
  by_cases h960 : s ≤ 960
  · exact TotientCounterexample.RepeatedRange_897_960.range897_960 s (by omega) h960
  by_cases h1024 : s ≤ 1024
  · exact TotientCounterexample.RepeatedRange_961_1024.range961_1024 s (by omega) h1024
  by_cases h1088 : s ≤ 1088
  · exact TotientCounterexample.RepeatedRange_1025_1088.range1025_1088 s (by omega) h1088
  by_cases h1152 : s ≤ 1152
  · exact TotientCounterexample.RepeatedRange_1089_1152.range1089_1152 s (by omega) h1152
  by_cases h1216 : s ≤ 1216
  · exact TotientCounterexample.RepeatedRange_1153_1216.range1153_1216 s (by omega) h1216
  by_cases h1280 : s ≤ 1280
  · exact TotientCounterexample.RepeatedRange_1217_1280.range1217_1280 s (by omega) h1280
  by_cases h1344 : s ≤ 1344
  · exact TotientCounterexample.RepeatedRange_1281_1344.range1281_1344 s (by omega) h1344
  by_cases h1408 : s ≤ 1408
  · exact TotientCounterexample.RepeatedRange_1345_1408.range1345_1408 s (by omega) h1408
  by_cases h1472 : s ≤ 1472
  · exact TotientCounterexample.RepeatedRange_1409_1472.range1409_1472 s (by omega) h1472
  by_cases h1536 : s ≤ 1536
  · exact TotientCounterexample.RepeatedRange_1473_1536.range1473_1536 s (by omega) h1536
  by_cases h1600 : s ≤ 1600
  · exact TotientCounterexample.RepeatedRange_1537_1600.range1537_1600 s (by omega) h1600
  by_cases h1664 : s ≤ 1664
  · exact TotientCounterexample.RepeatedRange_1601_1664.range1601_1664 s (by omega) h1664
  by_cases h1728 : s ≤ 1728
  · exact TotientCounterexample.RepeatedRange_1665_1728.range1665_1728 s (by omega) h1728
  by_cases h1792 : s ≤ 1792
  · exact TotientCounterexample.RepeatedRange_1729_1792.range1729_1792 s (by omega) h1792
  by_cases h1856 : s ≤ 1856
  · exact TotientCounterexample.RepeatedRange_1793_1856.range1793_1856 s (by omega) h1856
  by_cases h1920 : s ≤ 1920
  · exact TotientCounterexample.RepeatedRange_1857_1920.range1857_1920 s (by omega) h1920
  by_cases h1984 : s ≤ 1984
  · exact TotientCounterexample.RepeatedRange_1921_1984.range1921_1984 s (by omega) h1984
  by_cases h2048 : s ≤ 2048
  · exact TotientCounterexample.RepeatedRange_1985_2048.range1985_2048 s (by omega) h2048
  by_cases h2112 : s ≤ 2112
  · exact TotientCounterexample.RepeatedRange_2049_2112.range2049_2112 s (by omega) h2112
  by_cases h2176 : s ≤ 2176
  · exact TotientCounterexample.RepeatedRange_2113_2176.range2113_2176 s (by omega) h2176
  by_cases h2240 : s ≤ 2240
  · exact TotientCounterexample.RepeatedRange_2177_2240.range2177_2240 s (by omega) h2240
  by_cases h2304 : s ≤ 2304
  · exact TotientCounterexample.RepeatedRange_2241_2304.range2241_2304 s (by omega) h2304
  exact TotientCounterexample.RepeatedRange_2305_2325.range2305_2325 s (by omega) hi
end TotientCounterexample
#print axioms TotientCounterexample.repeated_complete
