# Yolo: Simplifier

## Building SPLean

To build this project, run:

```
lake exe cache get; lake build
```

## Running Experiments

All experiments are located in `/SPLean/Experiments`.
The main procedure is implemented in SPLean/Extra/NWO.lean.

- To run the old automation, set the options at the beginning of the experiment file as follows:

    ```
    set_option hsimp.verify true
    set_option hsimp.yolo true
    ```

- To run the new automation, first execute the fast untrusted automation phase:

    ```
    set_option hsimp.verify false
    set_option hsimp.yolo true
    ```

- Then, run proof reconstruction:

    ```
    set_option hsimp.verify false
    set_option hsimp.yolo false
    ```

To view the time spent on simplification automation, hover your cursor over `get_xsimp_time` to see the recorded duration.

```

